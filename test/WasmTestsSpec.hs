-- | A file's tests run as WasmGC, inside the compiler, give the report the
-- reference machine gives, byte for byte. See 'runTestsCachedWith'.
--
-- Every passing case that records its tests in @tests.txt@ runs through the
-- Wasm path with a cache of its own, so nothing is found from before. Wasm
-- must also not have stopped, unless a test there never finishes: a
-- harness that quietly fell back to the reference machine would give the
-- same report, and this is what notices it.
module WasmTestsSpec (wasmTestTests) where

import Compiler.Cache (openCache)
import Compiler.Run (entrySource, preparedSuite)
import Compiler.Test (Check (..), End (..), TestRun (..), Verdict (..), newCases, renderRuns, runTestsCachedWith)
import Data.ByteString qualified as BS
import Data.List (isInfixOf, sort)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Golden (readCase)
import System.Directory (doesFileExist, listDirectory)
import System.Environment (setEnv, unsetEnv)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty
import Test.Tasty.HUnit

wasmTestTests :: IO TestTree
wasmTestTests = do
  let dir = "test/cases/passing"
  names <- sort <$> listDirectory dir
  recorded <- filterIO (\name -> doesFileExist (dir </> name </> "tests.txt")) names
  pure (testGroup "Tests on Wasm" [testCase name (one (dir </> name)) | name <- recorded])
  where
    filterIO keep = fmap concat . traverse (\x -> (\ok -> [x | ok]) <$> keep x)

one :: FilePath -> Assertion
one dir = do
  input <- readCase dir
  want <- T.unpack . TE.decodeUtf8 <$> BS.readFile (dir </> "tests.txt")
  case preparedSuite input of
    Left _ -> assertFailure "the case does not prepare, but it records its tests"
    Right (program, prepared) ->
      withSystemTempDirectory "cache" $ \cacheDir -> do
        setEnv "HANDLER_CACHE" cacheDir
        cache <- openCache
        unsetEnv "HANDLER_CACHE"
        (results, onWasm, note) <- runTestsCachedWith newCases cache "compiler" program prepared
        let runs = map fst results
        assertEqual "the report" want (renderRuns (entrySource input) runs)
        if "did not finish" `isInfixOf` want
          then pure ()
          else do
            assertEqual "why Wasm stopped" Nothing note
            -- Nothing is kept, and Wasm did not stop, so every test that
            -- passed passed on Wasm, and only a failure went to the
            -- reference machine.
            assertEqual "every test that passed ran on Wasm" (length (filter passed runs)) onWasm
  where
    passed run = case runEnd run of
      Finished -> all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks run)
      _ -> False
