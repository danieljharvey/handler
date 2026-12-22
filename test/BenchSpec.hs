{-# LANGUAGE OverloadedStrings #-}

-- | Benches timed on Wasm. See "Compiler.Bench".
--
-- A time is never the same twice, so these check what the harness does
-- with one: the sizes it chose, how a bench ended, and what it says when a
-- check fails.
module BenchSpec (benchTests) where

import Compiler.Bench (BenchEnd (..), BenchRun (..), renderBenches, runBenches)
import Compiler.Cache (openCache)
import Compiler.Run (Input (..), entrySource, preparedBenches)
import Data.List (isInfixOf)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import System.Environment (setEnv, unsetEnv)
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty
import Test.Tasty.HUnit

benchTests :: TestTree
benchTests =
  testGroup
    "Benches on Wasm"
    [ testCase "the sizes grow by four until the target, and a second run says what changed" $ do
        (first, second) <- twice counting
        case first of
          [run] -> do
            let sizes = map fst (benchTimes run)
            assertBool "it ran more than one size" (length sizes > 1)
            assertEqual "each size is four times the last" (map (* 4) (init sizes)) (drop 1 sizes)
            assertBool "a check ran" (benchChecked run)
            assertGrown run
          _ -> assertFailure "one bench, one run"
        case second of
          [run] -> assertBool "the kept run is there" (not (M.null (benchBefore run)))
          _ -> assertFailure "one bench, one run",
      testCase "a check that fails stops the bench, and the reference machine says where" $ do
        (report, runs) <- once wrong
        case map benchEnd runs of
          [CheckFailed n _ _] -> assertBool "it failed at a size it ran" (n >= 1)
          _ -> assertFailure report
        assertBool report ("fail: off by one / counts   input:3:" `isInfixOf` report)
        assertBool report ("with n = 1" `isInfixOf` report),
      testCase "an int past 32 bits fails on Wasm and not on the reference machine" $ do
        (report, _) <- once overflowing
        assertBool report ("look for an int past 32 bits" `isInfixOf` report)
    ]
  where
    assertGrown run = case benchEnd run of
      Grown -> pure ()
      _ -> assertFailure "the bench did not grow to its end"

counting, wrong, overflowing :: Text
counting =
  T.unlines
    [ "let rec count acc n = if n == 0 then acc else count (acc + 1) (n - 1)",
      "",
      "bench \"count\" n = perform equal { title: \"counts\", got: count 0 n, want: n }",
      "",
      "let main = 0"
    ]
wrong =
  T.unlines
    [ "let rec count acc n = if n == 0 then acc else count (acc + 1) (n - 1)",
      "",
      "bench \"off by one\" n = perform equal { title: \"counts\", got: count 0 n, want: n + 1 }",
      "",
      "let main = 0"
    ]
overflowing =
  T.unlines
    [ "bench \"square\" n = perform equal { title: \"halved\", got: n * n / n, want: n }",
      "",
      "let main = 0"
    ]

-- | Time a file's benches with a cache of its own, and what it reports.
once :: Text -> IO (String, [BenchRun])
once source = withCache $ \run -> do
  runs <- run
  pure (renderBenches "input" source runs, runs)
  where
    withCache act = withSystemTempDirectory "cache" $ \dir -> act (timed dir source)

-- | Time a file's benches twice with one cache.
twice :: Text -> IO ([BenchRun], [BenchRun])
twice source = withSystemTempDirectory "cache" $ \dir -> (,) <$> timed dir source <*> timed dir source

timed :: FilePath -> Text -> IO [BenchRun]
timed dir source = do
  let input = Input "input.hnd" (M.singleton "input.hnd" source)
  setEnv "HANDLER_CACHE" dir
  cache <- openCache
  unsetEnv "HANDLER_CACHE"
  case preparedBenches input of
    Left _ -> assertFailure ("the benches do not prepare:\n" <> T.unpack (entrySource input)) >> pure []
    Right (program, prepared) -> runBenches cache "input.hnd" program prepared
