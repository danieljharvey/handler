{-# LANGUAGE OverloadedStrings #-}

module TestMain (main) where

import Compiler
  ( Effect (..),
    Env (..),
    Expr (..),
    Handler (..),
    Identifier (..),
    Lit (..),
    State (..),
    Step (..),
    Value (..),
    steps,
    stepsPrintWriter,
  )
import Data.Text (Text)
import Data.Text qualified as T
import Parser (parseExpr)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Tests" [parserTests, evalTests, deepHandlerTests]

-- | Check that the input parses to the expected expression.
parsesTo :: Text -> Expr -> Assertion
parsesTo input expected = parseExpr input @?= Right expected

-- | Evaluate the input, then compare it with the parsed expected output.
evaluatesToValue :: Text -> Value -> Assertion
evaluatesToValue input expectedValue =
  evaluatesToStep input (Done expectedValue)

-- | Evaluate the input, then compare it with the parsed expected output.
evaluatesToStep :: Text -> Step -> Assertion
evaluatesToStep input expectedStep = do
  inputExpr <- parseOrFail input
  let state = Eval inputExpr (Env mempty) []
  steps state @?= expectedStep

evaluatesToStepPrinter :: Text -> [String] -> Step -> Assertion
evaluatesToStepPrinter input expectedPrint expectedStep = do
  inputExpr <- parseOrFail input
  let state = Eval inputExpr (Env mempty) []
  stepsPrintWriter state @?= (expectedPrint, expectedStep)

parseOrFail :: Text -> IO Expr
parseOrFail input =
  case parseExpr input of
    Left err -> assertFailure ("could not parse " <> T.unpack input <> "\n" <> err)
    Right expr -> pure expr

parserTests :: TestTree
parserTests =
  testGroup
    "Parser"
    [ testCase "Int literal" $
        "10" `parsesTo` Lit (LInt 10),
      testCase "Unit literal" $
        "()" `parsesTo` Lit LUnit,
      testCase "Variable" $
        "x" `parsesTo` Var (Identifier "x"),
      testCase "Lambda" $
        "\\x -> x" `parsesTo` Lambda (Identifier "x") (Var (Identifier "x")),
      testCase "Application" $
        "(\\x -> x) 10"
          `parsesTo` App (Lambda (Identifier "x") (Var (Identifier "x"))) (Lit (LInt 10)),
      testCase "Application goes to the left" $
        "f 1 2"
          `parsesTo` App (App (Var (Identifier "f")) (Lit (LInt 1))) (Lit (LInt 2)),
      testCase "Let" $
        "let x = 1 in x"
          `parsesTo` Let (Identifier "x") (Lit (LInt 1)) (Var (Identifier "x")),
      testCase "Perform" $
        "perform read ()" `parsesTo` Perform (Effect "read") (Lit LUnit),
      testCase "Handle" $
        "handle perform read () with read x k -> k 42"
          `parsesTo` Handle
            (Perform (Effect "read") (Lit LUnit))
            Handler
              { hEffect = Effect "read",
                hParam = Identifier "x",
                hContinuation = Identifier "k",
                hBody = App (Var (Identifier "k")) (Lit (LInt 42))
              },
      testCase "A comment is not code" $
        "1 -- this is ignored" `parsesTo` Lit (LInt 1),
      testCase "A keyword is not a name" $
        assertBool "let alone must fail" (isLeft (parseExpr "let"))
    ]
  where
    isLeft = either (const True) (const False)

evalTests :: TestTree
evalTests = do
  testGroup
    "Eval"
    [ testCase "Literals do nothing" $
        "10" `evaluatesToValue` VLit (LInt 10),
      testCase "Run a function" $
        "(\\x -> x) 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a let" $
        "let a = 10 in 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a handle" $
        "handle perform read () with read x k -> k 42"
          `evaluatesToValue` VLit (LInt 42),
      testCase "print is blocked" $
        "perform print 42" `evaluatesToStep` Blocked (Effect "print") (VLit (LInt 42)) [],
      testCase "print is supplied by a higher power" $
        evaluatesToStepPrinter "perform print 42" ["42"] $
          Done (VLit LUnit)
    ]

-- | Handlers are deep. A resume reinstalls the handler, so one handler serves
-- every perform in the body.
deepHandlerTests :: TestTree
deepHandlerTests =
  testGroup
    "Deep handlers"
    [ testCase "Two performs in a row reach the same handler" $
        "handle (let a = perform read () in let b = perform read () in b) \
        \with read x k -> k 42"
          `evaluatesToValue` VLit (LInt 42),
      testCase "A resume reinstalls the handler, not the one around it" $
        evaluatesToStepPrinter
          "handle (let a = perform read () in let b = perform read () in perform print b) \
          \with read x k -> (handle k 1 with read y k2 -> k2 2)"
          ["1"]
          (Done (VLit LUnit)),
      testCase "The innermost handler wins" $
        "handle (handle perform read () with read x k -> k 1) \
        \with read y k2 -> k2 2"
          `evaluatesToValue` VLit (LInt 1),
      testCase "An inner handler forwards by performing again" $
        "handle (handle perform read () with read x k -> k (perform read ())) \
        \with read y k2 -> k2 2"
          `evaluatesToValue` VLit (LInt 2)
    ]
