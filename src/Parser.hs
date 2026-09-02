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
  ( Arm (..),
    Clause (..),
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
    TypeTable,
    mergeSpan,
    renderPosition,
  )
import Data.Map qualified as M
import Data.Maybe (fromMaybe)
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
  | -- | Two variant types with a case of the same name. A constructor has to
    -- say which variant it belongs to on its own.
    DuplicateCase Span Label
  | UnknownCase Span Label
  | MissingArm Span Label
  | ArmNotInVariant Span Label
  | DuplicateArm Span Label
  | -- | A type alias that stands for itself, directly or through others.
    RecursiveType Span TyName
  | -- | A type no terminating program can produce a value of.
    UninhabitedType Span TyName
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
  DuplicateCase s _ -> s
  UnknownCase s _ -> s
  MissingArm s _ -> s
  ArmNotInVariant s _ -> s
  DuplicateArm s _ -> s
  RecursiveType s _ -> s
  UninhabitedType s _ -> s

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
  DuplicateCase _ (Label c) -> "the case " <> c <> " is declared twice"
  UnknownCase _ (Label c) -> "no variant declares the case " <> c
  MissingArm _ (Label c) -> "the match has no arm for " <> c
  ArmNotInVariant _ (Label c) -> "the variant has no case " <> c
  DuplicateArm _ (Label c) -> "the match has two arms for " <> c
  RecursiveType _ (TyName t) -> "the type " <> t <> " stands for itself"
  UninhabitedType _ (TyName t) ->
    "nothing can be a "
      <> t
      <> ". Every way of building one needs another first."
      <> " A variant with a case that stops, or a field behind a function,"
      <> " gives it somewhere to end"

-- | Render an error against the input it came from, with a line and column.
renderParseError :: Text -> ParseError -> String
renderParseError _ (Syntax message) = message
renderParseError source (Resolve err) =
  renderPosition source (resolveSpan err) <> ": " <> resolveMessage err

-- | Parse a whole program: the declarations, then one block.
--
-- This also resolves each @perform@ to the effect that declares its
-- operation, and checks the names. See 'resolve'. Move that into its own
-- pass when the typechecker arrives.
parseProgram :: Text -> Either ParseError (Program Span)
parseProgram input =
  case runParser (spaceConsumer *> programParser <* eof) "input" input of
    Left err -> Left (Syntax (errorBundlePretty err))
    Right program -> either (Left . Resolve) Right (resolve program)

-- | Parse a block with no declarations. A @perform@ cannot resolve without
-- a declaration, so this rejects one.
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
    "type",
    "match",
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
--
-- A name starts in lower case or with an underscore. A capital starts a
-- constructor instead, which is what tells @Ok 1@ from an application.
name :: Parser Text
name = lexeme (try (nameParser >>= reject))
  where
    nameParser = T.cons <$> (lowerChar <|> char '_') <*> takeWhileP Nothing isTail
    isTail c = isAlphaNumChar c || c == '_' || c == '\''
    isAlphaNumChar c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'])
    reject word
      | word `elem` keywords = fail ("keyword " <> T.unpack word <> " is not a name")
      | otherwise = pure word

identifier :: Parser Identifier
identifier = Identifier . T.unpack <$> name

-- | @Ok@. A constructor, told from a name by its first letter.
constructor :: Parser Label
constructor =
  lexeme (Label . T.unpack <$> (T.cons <$> upperChar <*> takeWhileP Nothing isTail))
  where
    isTail c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'] <> "_'")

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
      TVariant <$> angles (caseTypeParser `sepEndBy` symbol ","),
      toType <$> name
    ]
  where
    toType "int" = TInt
    toType "bool" = TBool
    toType "string" = TString
    toType "unit" = TUnit
    toType other = TVar (TyVar $ T.unpack other)

angles :: Parser a -> Parser a
angles = between (symbol "<") (symbol ">")

-- | @Ok : int@, one case of a variant type.
caseTypeParser :: Parser (Label, Ty)
caseTypeParser = (,) <$> constructor <* symbol ":" <*> typeParser

-- | @x : int@, one field of a record type.
fieldTypeParser :: Parser (Label, Ty)
fieldTypeParser = (,) <$> fieldLabel <* symbol ":" <*> typeParser

fieldLabel :: Parser Label
fieldLabel = Label . T.unpack <$> name

-------------------------------------------------------------------------------
-- declarations
-------------------------------------------------------------------------------

-- | Type aliases, then effect declarations, then one block.
programParser :: Parser (Program Span)
programParser =
  Program <$> many typeDeclParser <*> many effectDeclParser <*> blockParser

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

-- | An expression. A binding is not one: see 'blockParser'.
--
-- The first three take the rest of the input as their body, so they cannot
-- be an operand. Write brackets around one to put it in an expression.
exprParser :: Parser (Expr Span)
exprParser =
  choice
    [ lambdaParser,
      handleParser,
      matchParser,
      ifParser,
      comparisonParser
    ]

-- | @match e with { Ok x -> this, Err s -> that }@, or a match on a value:
-- @match n with { 0 -> "none", 1 -> "one", other -> "many" }@.
--
-- The first arm settles which of the two it is, and every other arm has to
-- agree. A match on a value is an @if@ chain over @==@ by the time anything
-- else sees it, so 'Match' in the tree is always a match on a variant.
matchParser :: Parser (Expr Span)
matchParser = do
  start <- getOffset
  keyword "match"
  subject <- exprParser
  keyword "with"
  arms <- braces (rawArmParser `sepEndBy1` symbol ",")
  end <- getOffset
  buildMatch (Span start end) subject arms

-- | One arm, before the kind of the match is settled. Each carries the
-- offset it starts at, so a complaint points at the arm and not at the
-- brace.
data RawArm
  = -- | @Ok x -> body@
    CaseArm Int (Arm (Expr Span))
  | -- | @0 -> body@. The literal is an expression, because it becomes the
    -- right hand side of an @==@.
    LiteralArm Int (Expr Span) (Expr Span)
  | -- | @other -> body@. This one matches whatever is left.
    DefaultArm Int Pattern (Expr Span)

rawArmOffset :: RawArm -> Int
rawArmOffset = \case
  CaseArm offset _ -> offset
  LiteralArm offset _ _ -> offset
  DefaultArm offset _ _ -> offset

rawArmParser :: Parser RawArm
rawArmParser = do
  offset <- getOffset
  choice
    [ CaseArm offset <$> caseArmParser,
      do
        literal <- literalPatternParser
        _ <- symbol "->"
        LiteralArm offset literal <$> blockParser,
      do
        pattern <- patternParser
        _ <- symbol "->"
        DefaultArm offset pattern <$> blockParser
    ]

-- | @Ok x -> body@, @Ok { left, right } -> body@, or @Nil -> body@.
--
-- The payload pattern is optional, because a case that carries a unit has
-- nothing worth naming.
caseArmParser :: Parser (Arm (Expr Span))
caseArmParser = do
  armCase <- constructor
  payload <- optional patternParser
  _ <- symbol "->"
  body <- blockParser
  pure $ case payload of
    Just (PName _ held) -> Arm {armCase, armBind = held, armBody = body}
    Just pattern ->
      let ann = patternSpan pattern
          held = generated ann
       in Arm
            { armCase,
              armBind = held,
              armBody = bindPattern (Expr ann (Var held)) pattern body
            }
    Nothing -> Arm {armCase, armBind = generated (exprAnn body), armBody = body}

-- | Turn the arms into a tree, or say why they are not a match.
buildMatch :: Span -> Expr Span -> [RawArm] -> Parser (Expr Span)
buildMatch ann subject arms = case arms of
  (CaseArm _ _ : _) -> Expr ann . Match subject <$> traverse onlyCase arms
  _ -> valueMatch (init arms) (last arms)
  where
    onlyCase (CaseArm _ arm) = pure arm
    onlyCase other = mixed (rawArmOffset other)

    mixed offset =
      failAt
        offset
        "a match takes arms of one kind: every arm names a case, or every arm is a value"

    -- Everything before the last arm is a test, and the last arm takes what
    -- is left. A literal cannot do that, and a binding after one can never
    -- run.
    valueMatch earlier final = do
      tests <- traverse onlyLiteral earlier
      case final of
        CaseArm offset _ -> mixed offset
        LiteralArm offset literal body
          -- true and false are every bool, so those two arms need no third.
          | [(first, firstBody)] <- tests,
            bothBools first literal -> do
              let held = generated (exprAnn subject)
              pure
                ( Expr
                    ann
                    ( Let
                        held
                        subject
                        (test held (first, firstBody) body)
                    )
                )
          | otherwise ->
              failAt
                offset
                "the last arm of a match on a value has to bind a name, because a literal does not cover every value"
        DefaultArm _ pattern body -> do
          let held = generated (exprAnn subject)
              rest = bindPattern (Expr (exprAnn subject) (Var held)) pattern body
          pure (Expr ann (Let held subject (foldr (test held) rest tests)))

    onlyLiteral (LiteralArm _ literal body) = pure (literal, body)
    onlyLiteral (CaseArm offset _) = mixed offset
    onlyLiteral (DefaultArm offset _ _) =
      failAt offset "this arm takes every value, so nothing after it can run"

    bothBools left right = case (exprBody left, exprBody right) of
      (Lit (LBool a), Lit (LBool b)) -> a /= b
      _ -> False

    test held (literal, body) rest =
      let mark = exprAnn literal
          same = Expr mark (Prim PEq (Expr mark (Var held)) literal)
       in Expr mark (If same body rest)

-- | A literal an arm may test. These are the values @==@ compares.
literalPatternParser :: Parser (Expr Span)
literalPatternParser =
  choice
    [ spanned (Lit . LInt <$> integer),
      spanned (Lit . LString <$> stringLiteral),
      spanned (Lit (LBool True) <$ keyword "true"),
      spanned (Lit (LBool False) <$ keyword "false"),
      try (spanned (Lit LUnit <$ (symbol "(" *> symbol ")")))
    ]

-- | Complain about the input at an offset that has already gone past.
failAt :: Int -> String -> Parser a
failAt offset message = do
  setOffset offset
  fail message

-------------------------------------------------------------------------------
-- patterns
-------------------------------------------------------------------------------

-- | What an arm may bind.
--
-- Both of these always match, so a variant arm stays irrefutable and the
-- check that every case has an arm is unchanged. A literal is not here: it
-- is a test, and 'buildMatch' holds it.
data Pattern
  = PName Span Identifier
  | -- | @{ head, tail }@, or @{ head = h }@ to name it something else.
    PFields Span [(Label, Pattern)]

patternSpan :: Pattern -> Span
patternSpan = \case
  PName ann _ -> ann
  PFields ann _ -> ann

patternParser :: Parser Pattern
patternParser = do
  start <- getOffset
  shape <-
    choice
      [ Left <$> identifier,
        Right <$> braces (fieldPatternParser `sepEndBy1` symbol ",")
      ]
  end <- getOffset
  pure $ case shape of
    Left held -> PName (Span start end) held
    Right fields -> PFields (Span start end) fields

-- | @x@ binds the field to its own name. @x = p@ binds it to a pattern.
fieldPatternParser :: Parser (Label, Pattern)
fieldPatternParser = do
  start <- getOffset
  field@(Label spelled) <- fieldLabel
  end <- getOffset
  pattern <- optional (symbol "=" *> patternParser)
  pure (field, fromMaybe (PName (Span start end) (Identifier spelled)) pattern)

-- | Bind everything a pattern names, around the body.
--
-- The subject is a variable, so reading it once per field costs nothing.
bindPattern :: Expr Span -> Pattern -> Expr Span -> Expr Span
bindPattern subject pattern body = case pattern of
  PName ann held -> Expr ann (Let held subject body)
  PFields ann fields -> foldr one body fields
    where
      one (label, inner) rest =
        let mark = patternSpan inner
            field = Expr mark (Field subject label)
         in case inner of
              PName _ held -> Expr ann (Let held field rest)
              PFields {} ->
                let held = generated mark
                 in Expr
                      ann
                      ( Let
                          held
                          field
                          (bindPattern (Expr mark (Var held)) inner rest)
                      )

-- | A name for something the source did not name.
--
-- @$@ is not an identifier character, so this cannot be a name a program
-- already uses. The offset makes it unique, because two patterns cannot
-- start in the same place.
generated :: Span -> Identifier
generated (Span start _) = Identifier ("$" <> show start)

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

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

-- | A block: any number of bindings separated by @;@, then the expression
-- they are for.
--
-- > let x = 1;
-- > let rec count n = if n == 0 then 0 else 1 + count (n - 1);
-- > count x
--
-- An expression before a @;@ is a binding too, to a name nothing reads.
--
-- A block is the whole program, what brackets hold, and the body of a match
-- arm or a handler clause. It is nowhere else, so @let f x = e; rest@ reads
-- one way only: @rest@ is not part of @e@.
blockParser :: Parser (Expr Span)
blockParser = do
  start <- getOffset
  choice [binding start, plain start]
  where
    -- A @let@ commits as soon as its keyword is read, so a missing @;@ is
    -- reported where it is missing.
    binding start = do
      build <- letBindingParser
      _ <- symbol ";"
      wrap start build <$> blockParser

    -- An expression before a @;@ binds a name nothing reads. That is what
    -- makes @perform print 1; 2@ a block of two statements.
    plain start = do
      first <- exprParser
      option first $ do
        _ <- symbol ";"
        wrap start (Let (Identifier "_") first) <$> blockParser

    -- A binding covers itself and everything after it.
    wrap start build body =
      Expr (Span start (spanEnd (exprAnn body))) (build body)

-- | @let x = e@, @let f x y = e@, or @let rec f x y = e@.
--
-- A recursive binding names its parameters, so it can only be a function.
-- That is the whole restriction: there is no syntax for a recursive value.
letBindingParser :: Parser (Expr Span -> ExprF (Expr Span))
letBindingParser = do
  keyword "let"
  recursive <- optional (keyword "rec")
  case recursive of
    Nothing -> do
      var <- identifier
      params <- many identifier
      _ <- symbol "="
      bound <- exprParser
      pure (Let var (foldr nested bound params))
    Just () -> do
      self <- identifier
      param <- identifier
      more <- many identifier
      _ <- symbol "="
      body <- exprParser
      pure (LetRec self param (foldr nested body more))
  where
    -- @let f x y = e@ is @let f = \x -> \y -> e@. A made-up lambda takes the
    -- span of the body it wraps.
    nested param body = Expr (exprAnn body) (Lambda param body)

-- | @handle expr with console { return x -> x, print_int i k -> k () }@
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
  parts <- braces (clausePartParser `sepEndBy1` symbol ",")
  let hReturn = listToMaybeOne [r | ReturnPart r <- parts]
      hClauses = [c | ClausePart c <- parts]
  pure Handler {hEffect, hReturn, hClauses}
  where
    listToMaybeOne [x] = Just x
    listToMaybeOne _ = Nothing

data ClausePart
  = ReturnPart (Identifier, Expr Span)
  | ClausePart (Clause (Expr Span))

-- | Clauses need the @,@ separator. Without it 'applicationParser' runs
-- @some atomParser@ into the next clause name and then fails on its arrow.
--
-- The separator is a comma and not a semicolon, because a clause body is a
-- block and a block already uses @;@.
clausePartParser :: Parser ClausePart
clausePartParser = choice [returnPartParser, opPartParser]

-- | @return x -> body@
returnPartParser :: Parser ClausePart
returnPartParser = do
  keyword "return"
  var <- identifier
  _ <- symbol "->"
  body <- blockParser
  pure (ReturnPart (var, body))

-- | @print_int i k -> body@
opPartParser :: Parser ClausePart
opPartParser = do
  cOperation <- operation
  cParam <- identifier
  cContinuation <- identifier
  _ <- symbol "->"
  cBody <- blockParser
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
      spanned (Variant <$> constructor <*> atomParser),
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

-- | @()@ is the unit literal. @(block)@ groups a block, and the span widens
-- to take in the brackets.
parensParser :: Parser (Expr Span)
parensParser = do
  start <- getOffset
  _ <- symbol "("
  inner <- optional blockParser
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
  table <- declaredTypes types
  let named = [t {tdType = M.findWithDefault (tdType t) (tdName t) table} | t <- types]
  cases <- uniqueCases named
  effects <- uniqueEffects
  operations <- uniqueOperations
  let referred = map (referDecl table) decls
  Program named referred <$> go cases effects operations body
  where
    -- A signature that mentions a declared type refers to it by name.
    referDecl table decl =
      decl
        { edOps =
            [ sig
                { opParam = refer table (opParam sig),
                  opResult = refer table (opResult sig)
                }
            | sig <- edOps decl
            ]
        }
    refer table ty = case ty of
      TVar (TyVar spelled)
        | M.member (TyName spelled) table -> TNamed (TyName spelled)
      TFun from to -> TFun (refer table from) (refer table to)
      TRecord fields -> TRecord [(f, refer table t) | (f, t) <- fields]
      TVariant cases -> TVariant [(c, refer table t) | (c, t) <- cases]
      other -> other
    -- A constructor says which variant it belongs to on its own, the way an
    -- operation says which effect it belongs to. So a case name is used by
    -- one variant and no other.
    uniqueCases named =
      case firstDuplicate fst (allCases named) of
        Just (repeated, _) -> Left (DuplicateCase (spanOf named repeated) repeated)
        Nothing -> Right (M.fromList (allCases named))
    allCases named =
      [ (name', map fst variantCases)
      | TypeDecl _ _ (TVariant variantCases) <- named,
        (name', _) <- variantCases
      ]
    spanOf named wanted =
      case [at | TypeDecl at _ (TVariant variantCases) <- named, wanted `elem` map fst variantCases] of
        (at : _) -> at
        [] -> Span 0 0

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

    go cases effects operations = walk
      where
        walk (Expr ann body') = Expr ann <$> walkF ann body'

        walkF ann (Variant made payload) = case M.lookup made cases of
          Nothing -> Left (UnknownCase ann made)
          Just _ -> Variant made <$> walk payload
        walkF ann (Match subject arms) = do
          checkArms ann cases arms
          Match <$> walk subject <*> traverse (traverse walk) arms
        walkF ann (Perform _ op arg) =
          case M.lookup op operations of
            Nothing -> Left (UnknownOperation ann op)
            Just found -> Perform found op <$> walk arg
        walkF ann (Handle inner handler) = do
          checkHandler ann effects handler
          Handle <$> walk inner <*> traverse walk handler
        walkF _ other = traverse walk other

-- | Check the declared types and turn every mention of one into a reference.
--
-- A type may mention itself, so long as the mention is __guarded__: it sits
-- inside a record field or a variant case, where a value of it is a step
-- further in. @type list = < Cons : { tail : list } >@ is fine.
-- @type a = a@ is not, because it says nothing at all.
declaredTypes :: [TypeDecl] -> Either ResolveError TypeTable
declaredTypes types = do
  case firstDuplicate tdName types of
    Just decl -> Left (DuplicateType (tdSpan decl) (tdName decl))
    Nothing -> Right ()
  mapM_ guarded types
  let table = M.fromList [(tdName t, referenced (tdType t)) | t <- types]
  case [t | t <- types, tdName t `S.notMember` inhabited table] of
    (barren : _) -> Left (UninhabitedType (tdSpan barren) (tdName barren))
    [] -> Right table
  where
    declared = S.fromList (map tdName types)
    -- A name mentioned in a type is a reference to it.
    referenced ty = case ty of
      TVar (TyVar spelled)
        | TyName spelled `S.member` declared -> TNamed (TyName spelled)
      TFun from to -> TFun (referenced from) (referenced to)
      TRecord fields -> TRecord [(f, referenced t) | (f, t) <- fields]
      TVariant cases -> TVariant [(c, referenced t) | (c, t) <- cases]
      other -> other
    -- Follow names that are not behind a field or a case. Reaching the one
    -- we started from means the type stands for itself.
    guarded decl = walk mempty (tdName decl) (tdType decl)
      where
        walk seen wanted ty = case ty of
          TVar (TyVar spelled)
            | TyName spelled `S.member` declared ->
                if TyName spelled == wanted || TyName spelled `S.member` seen
                  then Left (RecursiveType (tdSpan decl) (tdName decl))
                  else case [t | t <- types, tdName t == TyName spelled] of
                    (found : _) ->
                      walk (S.insert (TyName spelled) seen) wanted (tdType found)
                    [] -> Right ()
          TFun from to -> walk seen wanted from >> walk seen wanted to
          -- A field or a case guards what is inside it.
          TRecord _ -> Right ()
          TVariant _ -> Right ()
          _ -> Right ()

-- | The types a terminating program can produce a value of.
--
-- A record needs every field, a variant needs one case, and a scalar is one
-- already. An arrow is always one: a closure is built without running its
-- body, so a function that never returns is still a value.
--
-- Start with nothing and keep adding, so a name only counts once something
-- else has shown it can be built.
inhabited :: TypeTable -> S.Set TyName
inhabited table = settle mempty
  where
    settle known =
      let next = S.fromList [known' | (known', ty) <- M.toList table, ok known ty]
       in if next == known then known else settle next
    ok known ty = case ty of
      TNamed found -> found `S.member` known
      TRecord fields -> all (ok known . snd) fields
      TVariant cases -> any (ok known . snd) cases
      TFun _ _ -> True
      _ -> True

-- | A match must have an arm for every case of its variant, and no others.
--
-- Which variant is worked out from the first arm, since a case name belongs
-- to one variant.
checkArms ::
  Span -> M.Map Label [Label] -> [Arm (Expr Span)] -> Either ResolveError ()
checkArms ann cases arms = case arms of
  [] -> Right ()
  (first : _) -> case M.lookup (armCase first) cases of
    Nothing -> Left (UnknownCase (armSpan first) (armCase first))
    Just declared -> do
      case firstDuplicate armCase arms of
        Just arm -> Left (DuplicateArm (armSpan arm) (armCase arm))
        Nothing -> Right ()
      case [c | c <- declared, c `notElem` map armCase arms] of
        (c : _) -> Left (MissingArm ann c)
        [] -> Right ()
      case [arm | arm <- arms, armCase arm `notElem` declared] of
        (arm : _) -> Left (ArmNotInVariant (armSpan arm) (armCase arm))
        [] -> Right ()

-- | An arm has no span of its own, so point at its body.
armSpan :: Arm (Expr Span) -> Span
armSpan = exprAnn . armBody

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
