-- | Two kinds of test live here.
--
-- Most behaviour is a case file under @test/cases@. See "GoldenSpec". Those
-- need no recompilation, so add a case by adding two files.
--
-- The rest are unit tests of things a source file cannot observe: the shape
-- of the tree the parser builds, the spans it records, and unification,
-- which nothing calls yet.
module TestMain (main) where

import CoreSpec (freeVarTests)
import GoldenSpec (goldenTests)
import MachineSpec (machineTests)
import ParserSpec (declarationTests, parserTests, spanTests)
import Test.Tasty
import UnifySpec (unifyTests)

main :: IO ()
main = do
  cases <- goldenTests
  wellFormed <- machineTests
  -- Recursion means a case can fail to stop. Five seconds is far more than
  -- any of them needs.
  defaultMain (localOption (mkTimeout 5000000) (tests cases wellFormed))

tests :: TestTree -> TestTree -> TestTree
tests cases wellFormed =
  testGroup
    "Tests"
    [ cases,
      wellFormed,
      freeVarTests,
      parserTests,
      spanTests,
      declarationTests,
      unifyTests
    ]
