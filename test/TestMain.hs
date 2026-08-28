-- | Every spec module contributes its own groups, so the tasty output keeps
-- the same shape it had when this was one file.
module TestMain (main) where

import EvalSpec (deepHandlerTests, evalTests, returnClauseTests)
import ParserSpec
  ( declarationTests,
    errorSpanTests,
    parserTests,
    resolveTests,
    spanTests,
  )
import Test.Tasty
import UnifySpec (unifyTests)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "Tests"
    [ parserTests,
      spanTests,
      declarationTests,
      resolveTests,
      errorSpanTests,
      evalTests,
      deepHandlerTests,
      returnClauseTests,
      unifyTests
    ]
