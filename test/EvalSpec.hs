{-# LANGUAGE OverloadedStrings #-}

-- | The CEK machine: evaluation, deep handlers and return clauses.
module EvalSpec (evalTests, deepHandlerTests, returnClauseTests) where

import Compiler
  ( Env (..),
    State (..),
    Step (..),
    Value (..),
    steps,
    stepsPrintWriter,
  )
import Compiler.Types
  ( Effect (..),
    Expr (..),
    Lit (..),
    Operation (..),
    Span,
  )
import Data.Text (Text)
import Data.Text qualified as T
import Helpers (decls)
import Parser (parseExpr, renderParseError)
import Test.Tasty
import Test.Tasty.HUnit

-- | Evaluate the input, then compare it with the expected value.
evaluatesToValue :: Text -> Value Span -> Assertion
evaluatesToValue input expectedValue =
  evaluatesToStep input (Done expectedValue)

-- | Evaluate the input, then compare it with the expected step.
evaluatesToStep :: Text -> Step Span -> Assertion
evaluatesToStep input expectedStep = do
  inputExpr <- parseOrFail (decls <> input)
  let state = Eval inputExpr (Env mempty) []
  steps state @?= expectedStep

evaluatesToStepPrinter :: Text -> [String] -> Step Span -> Assertion
evaluatesToStepPrinter input expectedPrint expectedStep = do
  inputExpr <- parseOrFail (decls <> input)
  let state = Eval inputExpr (Env mempty) []
  stepsPrintWriter state @?= (expectedPrint, expectedStep)

parseOrFail :: Text -> IO (Expr Span)
parseOrFail input =
  case parseExpr input of
    Left err ->
      assertFailure
        ("could not parse " <> T.unpack input <> "\n" <> renderParseError input err)
    Right expr -> pure expr

evalTests :: TestTree
evalTests =
  testGroup
    "Eval"
    [ testCase "Literals do nothing" $
        "10" `evaluatesToValue` VLit (LInt 10),
      testCase "Run a function" $
        "(\\x -> x) 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a let" $
        "let a = 10 in 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a handle" $
        "handle perform read () with reader { read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 42),
      testCase "print is blocked" $
        "perform print 42"
          `evaluatesToStep` Blocked
            (Effect "writer")
            (Operation "print")
            (VLit (LInt 42))
            [],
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
        \with reader { read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 42),
      testCase "A resume reinstalls the handler, not the one around it" $
        evaluatesToStepPrinter
          "handle (let a = perform read () in let b = perform read () in perform print b) \
          \with reader { read x k -> (handle k 1 with reader { read y k2 -> k2 2 }) }"
          ["1"]
          (Done (VLit LUnit)),
      testCase "The innermost handler wins" $
        "handle (handle perform read () with reader { read x k -> k 1 }) \
        \with reader { read y k2 -> k2 2 }"
          `evaluatesToValue` VLit (LInt 1),
      testCase "An inner handler forwards by performing again" $
        "handle (handle perform read () with reader { read x k -> k (perform read ()) }) \
        \with reader { read y k2 -> k2 2 }"
          `evaluatesToValue` VLit (LInt 2)
    ]

-- | A return clause runs when the mark pops, in the handler's own
-- environment. It is what lets a handler change the answer type.
returnClauseTests :: TestTree
returnClauseTests =
  testGroup
    "Return clauses"
    [ testCase "A return clause runs when the body performs nothing" $
        "handle 1 with reader { return r -> 99; read x k -> k x }"
          `evaluatesToValue` VLit (LInt 99),
      testCase "A return clause runs after a resume" $
        "handle (perform read ()) with reader { return r -> 7; read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 7),
      testCase "A return clause sees the handler's own environment" $
        "let z = 5 in handle 1 with reader { return r -> z; read x k -> k x }"
          `evaluatesToValue` VLit (LInt 5),
      testCase "A return clause may change the answer type" $
        "handle (perform read ()) with reader { return r -> (); read x k -> k 42 }"
          `evaluatesToValue` VLit LUnit
    ]
