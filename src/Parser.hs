{-# LANGUAGE OverloadedStrings #-}

module Parser
  ( parseProgram,
    parseExpr,
    ParseError (..),
    ResolveError (..),
    resolveSpan,
    renderParseError,
  )
where

import Compiler.Types
  ( Clause (..),
    Effect (..),
    EffectDecl (..),
    Expr (..),
    ExprF (..),
    Handler (..),
    Identifier (..),
    Label (..),
    Lit (..),
    OpSig (..),
    Operation (..),
    PrimOp (..),
    Program (..),
    Span (..),
    Ty (..),
    TyName (..),
    TyVar (..),
    TypeDecl (..),
    mergeSpan,
    renderPosition,
  )
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Void (Void)
import Text.Megaparsec hiding (Label, ParseError, label)
import Text.Megaparsec.Char
import Text.Megaparsec.Char.Lexer qualified as L

type Parser = Parsec Void Text

data ParseError
  = -- | The input is not a program. Megaparsec already renders these.
    Syntax String
  | -- | The input parses but a name does not line up.
    Resolve ResolveError
  deriving (Eq, Ord, Show)

-- | Every one of these becomes a typechecker error once phase 2 lands, so
-- they carry a span from the start.
data ResolveError
  = DuplicateEffect Span Effect
  | DuplicateOperation Span Operation
  | UnknownOperation Span Operation
  | UnknownEffect Span Effect
  | MissingClause Span Effect Operation
  | ClauseNotInEffect Span Effect Operation
  | DuplicateClause Span Effect Operation
  | DuplicateType Span TyName
  | -- | A type alias that stands for itself, directly or through others.
    RecursiveType Span TyName
  deriving (Eq, Ord, Show)

-- | Where to point at in the input.
resolveSpan :: ResolveError -> Span
resolveSpan = \case
  DuplicateEffect s _ -> s
  DuplicateOperation s _ -> s
  UnknownOperation s _ -> s
  UnknownEffect s _ -> s
  MissingClause s _ _ -> s
  ClauseNotInEffect s _ _ -> s
  DuplicateClause s _ _ -> s
  DuplicateType s _ -> s
  RecursiveType s _ -> s

resolveMessage :: ResolveError -> String
resolveMessage = \case
  DuplicateEffect _ (Effect e) -> "the effect " <> e <> " is declared twice"
  DuplicateOperation _ (Operation o) -> "the operation " <> o <> " is declared twice"
  UnknownOperation _ (Operation o) -> "no effect declares the operation " <> o
  UnknownEffect _ (Effect e) -> "no effect named " <> e <> " is declared"
  MissingClause _ (Effect e) (Operation o) ->
    "the handler for " <> e <> " has no clause for " <> o
  ClauseNotInEffect _ (Effect e) (Operation o) ->
    "the effect " <> e <> " has no operation " <> o
  DuplicateClause _ (Effect e) (Operation o) ->
    "the handler for " <> e <> " has two clauses for " <> o
  DuplicateType _ (TyName t) -> "the type " <> t <> " is declared twice"
  RecursiveType _ (TyName t) -> "the type " <> t <> " stands for itself"

-- | Render an error against the input it came from, with a line and column.
renderParseError :: Text -> ParseError -> String
renderParseError _ (Syntax message) = message
renderParseError source (Resolve err) =
  renderPosition source (resolveSpan err) <> ": " <> resolveMessage err

-- | Parse a whole program: the effect declarations, then one expression.
--
-- This also resolves each @perform@ to the effect that declares its
-- operation, and checks the names. See 'resolve'. Move that into its own
-- pass when the typechecker arrives.
parseProgram :: Text -> Either ParseError (Program Span)
parseProgram input =
  case runParser (spaceConsumer *> programParser <* eof) "input" input of
    Left err -> Left (Syntax (errorBundlePretty err))
    Right program -> either (Left . Resolve) Right (resolve program)

-- | Parse an expression with no declarations. A @perform@ cannot resolve
-- without a declaration, so this rejects one.
parseExpr :: Text -> Either ParseError (Expr Span)
parseExpr = fmap pBody . parseProgram

-------------------------------------------------------------------------------
-- lexer
-------------------------------------------------------------------------------

spaceConsumer :: Parser ()
spaceConsumer =
  L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

lexeme :: Parser a -> Parser a
lexeme = L.lexeme spaceConsumer

symbol :: Text -> Parser Text
symbol = L.symbol spaceConsumer

-- | Words that cannot be an identifier.
keywords :: [Text]
keywords =
  [ "let",
    "in",
    "handle",
    "with",
    "perform",
    "effect",
    "return",
    "rec",
    "if",
    "then",
    "else",
    "true",
    "false"
  ]

identifierChar :: Parser Char
identifierChar = alphaNumChar <|> char '_' <|> char '\''

-- | Match one keyword. A longer word that starts with it does not match.
keyword :: Text -> Parser ()
keyword word = lexeme (try (string word *> notFollowedBy identifierChar))

-- | Match a name that is not a keyword.
name :: Parser Text
name = lexeme (try (nameParser >>= reject))
  where
    nameParser = T.cons <$> (letterChar <|> char '_') <*> takeWhileP Nothing isTail
    isTail c = isAlphaNumChar c || c == '_' || c == '\''
    isAlphaNumChar c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'])
    reject word
      | word `elem` keywords = fail ("keyword " <> T.unpack word <> " is not a name")
      | otherwise = pure word

identifier :: Parser Identifier
identifier = Identifier . T.unpack <$> name

effect :: Parser Effect
effect = Effect . T.unpack <$> name

operation :: Parser Operation
operation = Operation . T.unpack <$> name

integer :: Parser Int
integer = lexeme L.decimal

-- | @"text"@, with the usual escapes. 'L.charLiteral' reads one character of
-- Haskell-style source, which is what @\n@ and @\"@ need.
stringLiteral :: Parser String
stringLiteral = lexeme (char '"' *> manyTill L.charLiteral (char '"'))

-------------------------------------------------------------------------------
-- spans
-------------------------------------------------------------------------------

-- | Record the input range that one node covers.
--
-- The end offset is taken after the trailing whitespace, so it is where the
-- next token starts. That is good enough to point at an error and costs
-- nothing to collect.
spanned :: Parser (ExprF (Expr Span)) -> Parser (Expr Span)
spanned parser = do
  start <- getOffset
  body <- parser
  end <- getOffset
  pure (Expr (Span start end) body)

-------------------------------------------------------------------------------
-- types
-------------------------------------------------------------------------------

-- | @int -> unit@. The arrow goes to the right.
typeParser :: Parser Ty
typeParser = do
  from <- atomTypeParser
  option from (TFun from <$> (symbol "->" *> typeParser))

atomTypeParser :: Parser Ty
atomTypeParser =
  choice
    [ between (symbol "(") (symbol ")") typeParser,
      TRecord <$> braces (fieldTypeParser `sepEndBy` symbol ","),
      toType <$> name
    ]
  where
    toType "int" = TInt
    toType "bool" = TBool
    toType "string" = TString
    toType "unit" = TUnit
    toType other = TVar (TyVar $ T.unpack other)

-- | @x : int@, one field of a record type.
fieldTypeParser :: Parser (Label, Ty)
fieldTypeParser = (,) <$> fieldLabel <* symbol ":" <*> typeParser

fieldLabel :: Parser Label
fieldLabel = Label . T.unpack <$> name

-------------------------------------------------------------------------------
-- declarations
-------------------------------------------------------------------------------

-- | Type aliases, then effect declarations, then one expression.
programParser :: Parser (Program Span)
programParser =
  Program <$> many typeDeclParser <*> many effectDeclParser <*> exprParser

-- | @type point = { x : int, y : int }@
typeDeclParser :: Parser TypeDecl
typeDeclParser = do
  start <- getOffset
  keyword "type"
  tdName <- TyName . T.unpack <$> name
  _ <- symbol "="
  tdType <- typeParser
  end <- getOffset
  pure TypeDecl {tdSpan = Span start end, tdName, tdType}

-- | @effect console { print_int : int -> unit; read : unit -> int }@
effectDeclParser :: Parser EffectDecl
effectDeclParser = do
  start <- getOffset
  keyword "effect"
  edName <- effect
  edOps <- braces (opSigParser `sepEndBy1` symbol ";")
  end <- getOffset
  pure EffectDecl {edSpan = Span start end, edName, edOps}

opSigParser :: Parser OpSig
opSigParser = do
  start <- getOffset
  opName <- operation
  _ <- symbol ":"
  opParam <- atomTypeParser
  _ <- symbol "->"
  opResult <- typeParser
  end <- getOffset
  pure OpSig {opSpan = Span start end, opName, opParam, opResult}

braces :: Parser a -> Parser a
braces = between (symbol "{") (symbol "}")

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

-- | An expression.
--
-- The first four take the rest of the input as their body, so they cannot be
-- an operand. Write brackets around one to put it in an expression.
exprParser :: Parser (Expr Span)
exprParser =
  choice
    [ lambdaParser,
      letParser,
      handleParser,
      ifParser,
      comparisonParser
    ]

-- | @if cond then this else that@
ifParser :: Parser (Expr Span)
ifParser = spanned $ do
  keyword "if"
  condition <- exprParser
  keyword "then"
  this <- exprParser
  keyword "else"
  If condition this <$> exprParser

-- | @\\x -> body@
lambdaParser :: Parser (Expr Span)
lambdaParser = spanned $ do
  _ <- symbol "\\"
  arg <- identifier
  _ <- symbol "->"
  Lambda arg <$> exprParser

-- | @let x = expr in body@, or @let rec f x = expr in body@.
--
-- A recursive binding names its parameters, so it can only be a function.
-- That is the whole restriction: there is no syntax for a recursive value.
letParser :: Parser (Expr Span)
letParser = spanned $ do
  keyword "let"
  recursive <- optional (keyword "rec")
  case recursive of
    Nothing -> do
      var <- identifier
      _ <- symbol "="
      bound <- exprParser
      keyword "in"
      Let var bound <$> exprParser
    Just () -> do
      self <- identifier
      param <- identifier
      more <- many identifier
      _ <- symbol "="
      lambdaBody <- exprParser
      keyword "in"
      LetRec self param (foldr nested lambdaBody more) <$> exprParser
  where
    -- @let rec f x y = e@ is @f x = \y -> e@. A made-up lambda takes the span
    -- of the body it wraps.
    nested param body = Expr (exprAnn body) (Lambda param body)

-- | @handle expr with console { return x -> x; print_int i k -> k () }@
--
-- The effect label is parsed here. The clause set is checked in 'resolve'.
handleParser :: Parser (Expr Span)
handleParser = spanned $ do
  keyword "handle"
  body <- exprParser
  keyword "with"
  Handle body <$> handlerParser

handlerParser :: Parser (Handler (Expr Span))
handlerParser = do
  hEffect <- effect
  parts <- braces (clausePartParser `sepEndBy1` symbol ";")
  let hReturn = listToMaybeOne [r | ReturnPart r <- parts]
      hClauses = [c | ClausePart c <- parts]
  pure Handler {hEffect, hReturn, hClauses}
  where
    listToMaybeOne [x] = Just x
    listToMaybeOne _ = Nothing

data ClausePart
  = ReturnPart (Identifier, Expr Span)
  | ClausePart (Clause (Expr Span))

-- | Clauses need the @;@ separator. Without it 'applicationParser' runs
-- @some atomParser@ into the next clause name and then fails on its arrow.
clausePartParser :: Parser ClausePart
clausePartParser = choice [returnPartParser, opPartParser]

-- | @return x -> body@
returnPartParser :: Parser ClausePart
returnPartParser = do
  keyword "return"
  var <- identifier
  _ <- symbol "->"
  body <- exprParser
  pure (ReturnPart (var, body))

-- | @print_int i k -> body@
opPartParser :: Parser ClausePart
opPartParser = do
  cOperation <- operation
  cParam <- identifier
  cContinuation <- identifier
  _ <- symbol "->"
  cBody <- exprParser
  pure (ClausePart Clause {cOperation, cParam, cContinuation, cBody})

-- | @perform print_int atom@. The label is filled in by 'resolve'.
performParser :: Parser (Expr Span)
performParser = spanned $ do
  keyword "perform"
  Perform (Effect "") <$> operation <*> atomParser

-- | Comparison binds loosest, and does not chain. @a < b < c@ is not an
-- expression, because @a < b@ is a bool and @<@ takes two ints.
comparisonParser :: Parser (Expr Span)
comparisonParser = do
  left <- additiveParser
  option left (binary left <$> comparisonOp <*> additiveParser)

additiveParser :: Parser (Expr Span)
additiveParser = leftAssociative multiplicativeParser additiveOp

multiplicativeParser :: Parser (Expr Span)
multiplicativeParser = leftAssociative applicationParser multiplicativeOp

-- | One or more operands, folded to the left.
leftAssociative :: Parser (Expr Span) -> Parser PrimOp -> Parser (Expr Span)
leftAssociative operand operator = do
  first <- operand
  rest <- many ((,) <$> operator <*> operand)
  pure (foldl step first rest)
  where
    step left (op, right) = binary left op right

binary :: Expr Span -> PrimOp -> Expr Span -> Expr Span
binary left op right =
  Expr (mergeSpan (exprAnn left) (exprAnn right)) (Prim op left right)

comparisonOp :: Parser PrimOp
comparisonOp =
  choice
    [ PEq <$ operatorSymbol "==",
      PLess <$ operatorSymbol "<",
      PGreater <$ operatorSymbol ">"
    ]

-- | @++@ has to be tried before @+@, or the first half is taken alone.
additiveOp :: Parser PrimOp
additiveOp =
  choice
    [ PConcat <$ operatorSymbol "++",
      PAdd <$ operatorSymbol "+",
      PSub <$ operatorSymbol "-"
    ]

multiplicativeOp :: Parser PrimOp
multiplicativeOp = PMul <$ operatorSymbol "*"

-- | Match an operator, and not a longer one that starts with it. Without
-- this, @-@ takes the first half of an arrow.
operatorSymbol :: Text -> Parser ()
operatorSymbol op =
  lexeme (try (string op *> notFollowedBy (oneOf ("=<>-+*" :: String))))

-- | One or more atoms. Application goes to the left. Each App node spans
-- from the start of the function to the end of the argument.
applicationParser :: Parser (Expr Span)
applicationParser = foldl1 apply <$> some atomParser
  where
    apply fn arg =
      Expr (mergeSpan (exprAnn fn) (exprAnn arg)) (App fn arg)

-- | An atom, then any number of @.field@ suffixes.
--
-- The dot binds tighter than application, so @f r.x@ applies @f@ to @r.x@.
-- No space is allowed before the dot, which is what keeps it out of the way
-- of everything else.
atomParser :: Parser (Expr Span)
atomParser = do
  start <- getOffset
  first <- headParser
  labels <- many (try (char '.') *> fieldLabel)
  end <- getOffset
  pure (foldl (\record field -> Expr (Span start end) (Field record field)) first labels)

headParser :: Parser (Expr Span)
headParser =
  choice
    [ parensParser,
      recordParser,
      performParser,
      spanned (Lit . LInt <$> integer),
      spanned (Lit . LString <$> stringLiteral),
      spanned (Lit (LBool True) <$ keyword "true"),
      spanned (Lit (LBool False) <$ keyword "false"),
      spanned (Var <$> identifier)
    ]

-- | @{ x = 1, y = 2 }@
recordParser :: Parser (Expr Span)
recordParser = spanned (Record <$> braces (fieldParser `sepEndBy` symbol ","))
  where
    fieldParser = (,) <$> fieldLabel <* symbol "=" <*> exprParser

-- | @()@ is the unit literal. @(expr)@ groups an expression, and the span
-- widens to take in the brackets.
parensParser :: Parser (Expr Span)
parensParser = do
  start <- getOffset
  _ <- symbol "("
  inner <- optional exprParser
  _ <- symbol ")"
  end <- getOffset
  pure $ case inner of
    Nothing -> Expr (Span start end) (Lit LUnit)
    Just expr -> expr {exprAnn = Span start end}

-------------------------------------------------------------------------------
-- resolve
-------------------------------------------------------------------------------

-- | Fill in the effect label on every @perform@, then check the names.
--
-- These are name checks, not type checks, so they land before the
-- typechecker. Every one of them becomes a typechecker error later.
--
-- A handler and a clause carry no span of their own. A handler error points
-- at the whole @handle@ expression, and a clause error points at the clause
-- body.
resolve :: Program Span -> Either ResolveError (Program Span)
resolve (Program types decls body) = do
  aliases <- expandAliases types
  effects <- uniqueEffects
  operations <- uniqueOperations
  let expanded = map (expandDecl aliases) decls
  Program (expandedTypes aliases types) expanded <$> go effects operations body
  where
    expandedTypes aliases =
      map (\t -> t {tdType = M.findWithDefault (tdType t) (tdName t) aliases})
    expandDecl aliases decl =
      decl
        { edOps =
            [ sig
                { opParam = substituteTy aliases (opParam sig),
                  opResult = substituteTy aliases (opResult sig)
                }
            | sig <- edOps decl
            ]
        }
    uniqueEffects =
      case firstDuplicate edName decls of
        Just decl -> Left (DuplicateEffect (edSpan decl) (edName decl))
        Nothing ->
          Right (M.fromList [(edName d, map opName (edOps d)) | d <- decls])

    uniqueOperations =
      case firstDuplicate opName [o | d <- decls, o <- edOps d] of
        Just sig -> Left (DuplicateOperation (opSpan sig) (opName sig))
        Nothing ->
          Right (M.fromList [(opName o, edName d) | d <- decls, o <- edOps d])

    go effects operations = walk
      where
        walk (Expr ann body') = Expr ann <$> walkF ann body'

        walkF ann (Perform _ op arg) =
          case M.lookup op operations of
            Nothing -> Left (UnknownOperation ann op)
            Just found -> Perform found op <$> walk arg
        walkF ann (Handle inner handler) = do
          checkHandler ann effects handler
          Handle <$> walk inner <*> traverse walk handler
        walkF _ other = traverse walk other

-- | Work out what each type alias stands for.
--
-- An alias is not a new type: it stands for its body everywhere. One may name
-- another, in any order, so this follows names until it reaches a shape. A
-- name that reaches itself has no shape, and is reported instead.
expandAliases :: [TypeDecl] -> Either ResolveError (M.Map TyName Ty)
expandAliases types = do
  case firstDuplicate tdName types of
    Just decl -> Left (DuplicateType (tdSpan decl) (tdName decl))
    Nothing -> Right ()
  M.fromList <$> traverse expandOne types
  where
    raw = M.fromList [(tdName t, t) | t <- types]
    expandOne decl = (,) (tdName decl) <$> walk mempty decl (tdType decl)
    walk seen decl ty = case ty of
      TVar (TyVar spelled)
        | Just found <- M.lookup (TyName spelled) raw ->
            if TyName spelled `S.member` seen
              then Left (RecursiveType (tdSpan decl) (tdName decl))
              else
                -- Keep the name an alias used inside another alias, so a
                -- record of inches says inches.
                TNamed (TyName spelled)
                  <$> walk (S.insert (TyName spelled) seen) decl (tdType found)
      TFun from to -> TFun <$> walk seen decl from <*> walk seen decl to
      TRecord fields ->
        TRecord
          <$> traverse (\(name', field) -> (,) name' <$> walk seen decl field) fields
      TNamed named inner -> TNamed named <$> walk seen decl inner
      other -> Right other

-- | Put every alias's shape in place of its name.
substituteTy :: M.Map TyName Ty -> Ty -> Ty
substituteTy aliases = go
  where
    go ty = case ty of
      TVar (TyVar spelled)
        | Just found <- M.lookup (TyName spelled) aliases ->
            TNamed (TyName spelled) found
      TFun from to -> TFun (go from) (go to)
      TRecord fields -> TRecord [(name', go field) | (name', field) <- fields]
      TNamed named inner -> TNamed named (go inner)
      other -> other

-- | A handler must supply a clause for every operation of its effect, and no
-- others.
checkHandler ::
  Span -> M.Map Effect [Operation] -> Handler (Expr Span) -> Either ResolveError ()
checkHandler ann effects handler =
  case M.lookup effectName effects of
    Nothing -> Left (UnknownEffect ann effectName)
    Just declared -> do
      case firstDuplicate cOperation clauses of
        Just clause ->
          Left (DuplicateClause (clauseSpan clause) effectName (cOperation clause))
        Nothing -> Right ()
      case [o | o <- declared, o `notElem` supplied] of
        (o : _) -> Left (MissingClause ann effectName o)
        [] -> Right ()
      case [c | c <- clauses, cOperation c `notElem` declared] of
        (c : _) -> Left (ClauseNotInEffect (clauseSpan c) effectName (cOperation c))
        [] -> Right ()
  where
    effectName = hEffect handler
    clauses = hClauses handler
    supplied = map cOperation clauses

-- | A clause has no span of its own, so point at its body.
clauseSpan :: Clause (Expr Span) -> Span
clauseSpan = exprAnn . cBody

-- | The first element whose key was already seen.
firstDuplicate :: (Ord k) => (a -> k) -> [a] -> Maybe a
firstDuplicate key = go S.empty
  where
    go _ [] = Nothing
    go seen (x : xs)
      | key x `S.member` seen = Just x
      | otherwise = go (S.insert (key x) seen) xs
