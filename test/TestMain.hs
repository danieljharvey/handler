-- | Two kinds of test live here.
--
-- Most behaviour is a case file under @test/cases@. See "GoldenSpec". Those
-- need no recompilation, so add a case by adding two files.
--
-- The rest are unit tests of things a source file cannot observe: the shape
-- of the tree the parser builds, the spans it records, and unification,
-- which nothing calls yet.
module TestMain (main) where

import CacheSpec (cacheTests)
import ComponentSpec (componentTests)
import CoreSpec (freeVarTests)
import GoldenSpec (goldenTests)
import MachineSpec (machineTests)
import ParserSpec (declarationTests, parserTests, spanTests)
import PrintSpec (printTests)
import ExamplesSpec (exampleTests)
import Test.Tasty
import UnifySpec (unifyTests)
import UnitSpec (unitTests)

main :: IO ()
main = do
  cases <- goldenTests
  wellFormed <- machineTests
  components <- componentTests
  printing <- printTests
  units <- unitTests
  -- A property in an example plays the game itself, for a hundred cases,
  -- which takes tens of seconds on the reference machine. So the examples
  -- may run long, and everything else still has five seconds.
  examples <- localOption (mkTimeout 300000000) <$> exampleTests
  -- Recursion means a case can fail to stop. Five seconds is far more than
  -- any of them needs.
  defaultMain
    ( localOption
        (mkTimeout 5000000)
        (tests cases wellFormed components printing units examples)
    )

tests :: TestTree -> TestTree -> TestTree -> TestTree -> TestTree -> TestTree -> TestTree
tests cases wellFormed components printing units examples =
  testGroup
    "Tests"
    [ cases,
      wellFormed,
      components,
      printing,
      units,
      examples,
      freeVarTests,
      cacheTests,
      parserTests,
      spanTests,
      declarationTests,
      unifyTests
    ]
