-- | Two kinds of test live here.
--
-- Most behaviour is a case file under @test/cases@. See "GoldenSpec". Those
-- need no recompilation, so add a case by adding two files.
--
-- The rest are unit tests of things a source file cannot observe: the shape
-- of the tree the parser builds, the spans it records, and unification,
-- which nothing calls yet.
module TestMain (main) where

import BenchSpec (benchTests)
import CacheSpec (cacheTests)
import Compiler.Utf8 (useUtf8)
import ComponentSpec (componentTests)
import CoreSpec (deadBranchTests, freeVarTests, joinPointTests)
import DiagnoseSpec (diagnoseTests)
import ExamplesSpec (exampleTests)
import GoldenSpec (goldenTests)
import MachineSpec (machineTests)
import ParserSpec (declarationTests, parserTests, spanTests)
import PrintSpec (printTests)
import Test.Tasty
import UnifySpec (unifyTests)
import UnitSpec (unitTests)
import WasmTestsSpec (wasmTestTests)

main :: IO ()
main = do
  useUtf8
  cases <- goldenTests
  wellFormed <- machineTests
  components <- componentTests
  printing <- printTests
  units <- unitTests
  -- A property in an example plays the game itself, for a hundred cases,
  -- which takes tens of seconds on the reference machine. So the examples
  -- may run long, and everything else still has fifteen seconds.
  examples <- localOption (mkTimeout 300000000) <$> exampleTests
  -- A test that never ends uses up its fuel on Wasm before the reference
  -- machine reports it, which can take longer than fifteen seconds.
  onWasm <- localOption (mkTimeout 60000000) <$> wasmTestTests
  -- Recursion means a case can fail to stop, so each test has a limit. A
  -- test that never ends runs its 100000000 steps first, which takes about
  -- four seconds here and more on a CI runner, so the limit is fifteen.
  defaultMain
    ( localOption
        (mkTimeout 15000000)
        (tests cases wellFormed components printing units examples onWasm)
    )

tests :: TestTree -> TestTree -> TestTree -> TestTree -> TestTree -> TestTree -> TestTree -> TestTree
tests cases wellFormed components printing units examples onWasm =
  testGroup
    "Tests"
    [ cases,
      wellFormed,
      components,
      printing,
      units,
      examples,
      onWasm,
      -- Each bench runs for about a second, five times at its largest size.
      localOption (mkTimeout 60000000) benchTests,
      freeVarTests,
      joinPointTests,
      deadBranchTests,
      cacheTests,
      diagnoseTests,
      parserTests,
      spanTests,
      declarationTests,
      unifyTests
    ]
