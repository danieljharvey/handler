{-# LANGUAGE OverloadedStrings #-}

module Parser (parseProgram, parseExpr, ParseError) where

import Compiler
  ( Clause (..),
    Effect (..),
    EffectDecl (..),
    Expr (..),
    ExprF (..),
    Handler (..),
    Identifier (..),
    Lit (..),
    OpSig (..),
    Operation (..),
    Program (..),
    Span (..),
    Ty (..),
    TyVar (..),
    mergeSpan,
  )
import Data.List (sort)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Data.Void (Void)
import Text.Megaparsec hiding (ParseError)
import Text.Megaparsec.Char
import Text.Megaparsec.Char.Lexer qualified as L

type Parser = Parsec Void Text

type ParseError = String

-- | Parse a whole program: the effect declarations, then one expression.
--
-- This also resolves each @perform@ to the effect that declares its
-- operation, and checks the names. See 'resolve'. Move that into its own
-- pass when the typechecker arrives.
parseProgram :: Text -> Either ParseError (Program Span)
parseProgram input =
  case runParser (spaceConsumer *> programParser <* eof) "input" input of
    Left err -> Left (errorBundlePretty err)
    Right program -> resolve program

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
keywords = ["let", "in", "handle", "with", "perform", "effect", "return"]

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
      toType <$> name
    ]
  where
    toType "int" = TInt
    toType "unit" = TUnit
    toType other = TVar (TyVar $ T.unpack other)

-------------------------------------------------------------------------------
-- declarations
-------------------------------------------------------------------------------

programParser :: Parser (Program Span)
programParser = Program <$> many effectDeclParser <*> exprParser

-- | @effect console { print_int : int -> unit; read : unit -> int }@
effectDeclParser :: Parser EffectDecl
effectDeclParser = do
  keyword "effect"
  edName <- effect
  edOps <- braces (opSigParser `sepEndBy1` symbol ";")
  pure EffectDecl {edName, edOps}

opSigParser :: Parser OpSig
opSigParser = do
  opName <- operation
  _ <- symbol ":"
  opParam <- atomTypeParser
  _ <- symbol "->"
  opResult <- typeParser
  pure OpSig {opName, opParam, opResult}

braces :: Parser a -> Parser a
braces = between (symbol "{") (symbol "}")

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

exprParser :: Parser (Expr Span)
exprParser =
  choice
    [ lambdaParser,
      letParser,
      handleParser,
      performParser,
      applicationParser
    ]

-- | @\\x -> body@
lambdaParser :: Parser (Expr Span)
lambdaParser = spanned $ do
  _ <- symbol "\\"
  arg <- identifier
  _ <- symbol "->"
  Lambda arg <$> exprParser

-- | @let x = expr in body@
letParser :: Parser (Expr Span)
letParser = spanned $ do
  keyword "let"
  var <- identifier
  _ <- symbol "="
  bound <- exprParser
  keyword "in"
  Let var bound <$> exprParser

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

-- | One or more atoms. Application goes to the left. Each App node spans
-- from the start of the function to the end of the argument.
applicationParser :: Parser (Expr Span)
applicationParser = foldl1 apply <$> some atomParser
  where
    apply fn arg =
      Expr (mergeSpan (exprAnn fn) (exprAnn arg)) (App fn arg)

atomParser :: Parser (Expr Span)
atomParser =
  choice
    [ parensParser,
      spanned (Lit . LInt <$> integer),
      spanned (Var <$> identifier)
    ]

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
resolve :: Program a -> Either ParseError (Program a)
resolve (Program decls body) = do
  effects <- uniqueEffects
  operations <- uniqueOperations
  Program decls <$> go effects operations body
  where
    uniqueEffects =
      case duplicates [edName d | d <- decls] of
        (Effect e : _) -> Left ("effect " <> e <> " is declared twice")
        [] -> Right (M.fromList [(edName d, map opName (edOps d)) | d <- decls])

    uniqueOperations =
      case duplicates [opName o | d <- decls, o <- edOps d] of
        (Operation o : _) -> Left ("operation " <> o <> " is declared twice")
        [] ->
          Right
            (M.fromList [(opName o, edName d) | d <- decls, o <- edOps d])

    go effects operations = walk
      where
        walk (Expr ann body') = Expr ann <$> walkF body'

        walkF (Perform _ op arg) =
          case M.lookup op operations of
            Nothing ->
              let Operation o = op
               in Left ("no effect declares the operation " <> o)
            Just found -> Perform found op <$> walk arg
        walkF (Handle inner handler) = do
          checkHandler effects handler
          Handle <$> walk inner <*> traverse walk handler
        walkF other = traverse walk other

    -- A handler must supply a clause for every operation of its effect, and
    -- no others.
    checkHandler effects handler =
      case M.lookup (hEffect handler) effects of
        Nothing ->
          let Effect e = hEffect handler
           in Left ("no effect named " <> e <> " is declared")
        Just declared ->
          let supplied = map cOperation (hClauses handler)
              Effect e = hEffect handler
           in case (missing declared supplied, missing supplied declared) of
                (Operation o : _, _) ->
                  Left ("handler for " <> e <> " has no clause for " <> o)
                (_, Operation o : _) ->
                  Left ("handler for " <> e <> " has no operation " <> o)
                _
                  | not (null (duplicates supplied)) ->
                      Left ("handler for " <> e <> " repeats a clause")
                  | otherwise -> Right ()

    missing wanted got = [w | w <- wanted, w `notElem` got]

duplicates :: (Ord a) => [a] -> [a]
duplicates xs = [a | (a : b : _) <- groupSorted (sort xs), a == b]
  where
    groupSorted [] = []
    groupSorted (y : ys) =
      let (same, rest) = span (== y) ys
       in (y : same) : groupSorted rest
