{-# LANGUAGE OverloadedStrings #-}

module Parser (parseExpr) where

import Compiler (Effect (..), Expr (..), Handler (..), Identifier (..), Lit (..))
import Data.Text (Text)
import Data.Text qualified as T
import Data.Void (Void)
import Text.Megaparsec
import Text.Megaparsec.Char
import Text.Megaparsec.Char.Lexer qualified as L

type Parser = Parsec Void Text

-- | Parse a whole expression. The input must contain nothing else.
parseExpr :: Text -> Either String Expr
parseExpr input =
  case runParser (spaceConsumer *> exprParser <* eof) "input" input of
    Left err -> Left (errorBundlePretty err)
    Right expr -> Right expr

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
keywords = ["let", "in", "handle", "with", "perform"]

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

integer :: Parser Int
integer = lexeme L.decimal

-------------------------------------------------------------------------------
-- parser
-------------------------------------------------------------------------------

exprParser :: Parser Expr
exprParser =
  choice
    [ lambdaParser,
      letParser,
      handleParser,
      performParser,
      applicationParser
    ]

-- | @\\x -> body@
lambdaParser :: Parser Expr
lambdaParser = do
  _ <- symbol "\\"
  arg <- identifier
  _ <- symbol "->"
  Lambda arg <$> exprParser

-- | @let x = expr in body@
letParser :: Parser Expr
letParser = do
  keyword "let"
  var <- identifier
  _ <- symbol "="
  bound <- exprParser
  keyword "in"
  Let var bound <$> exprParser

-- | @handle expr with effect x k -> body@
handleParser :: Parser Expr
handleParser = do
  keyword "handle"
  body <- exprParser
  keyword "with"
  Handle body <$> handlerParser

-- | @effect x k -> body@
handlerParser :: Parser Handler
handlerParser = do
  hEffect <- effect
  hParam <- identifier
  hContinuation <- identifier
  _ <- symbol "->"
  hBody <- exprParser
  pure Handler {hEffect, hParam, hContinuation, hBody}

-- | @perform effect atom@
performParser :: Parser Expr
performParser = do
  keyword "perform"
  Perform <$> effect <*> atomParser

-- | One or more atoms. Application goes to the left.
applicationParser :: Parser Expr
applicationParser = foldl1 App <$> some atomParser

atomParser :: Parser Expr
atomParser =
  choice
    [ parensParser,
      Lit . LInt <$> integer,
      Var <$> identifier
    ]

-- | @()@ is the unit literal. @(expr)@ groups an expression.
parensParser :: Parser Expr
parensParser = do
  _ <- symbol "("
  expr <- option (Lit LUnit) exprParser
  _ <- symbol ")"
  pure expr
