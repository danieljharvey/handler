-- | The case-file test suite.
--
-- A case is a directory. @test/cases/passing/<name>@ holds @input.hnd@ and
-- the @output.txt@ that running it must produce. @test/cases/failing/<name>@
-- holds @input.hnd@ and the @error.txt@ it must produce instead.
--
-- The directories are read when the suite starts, so a new case needs no
-- recompilation. Write @input.hnd@, run @just accept@ to record the result,
-- then read what it recorded before you commit it.
--
-- A case that also holds a @PENDING@ file is one the compiler cannot serve
-- yet. It must fail, and it passes the suite by failing. See 'pendingCase'.
--
-- Every case runs on all three machines. See 'everyMachine'.
module GoldenSpec (goldenTests) where

import Compiler.Load (link)
import Compiler.Run (Input (..), Outcome (..), entrySource, render, run, runTests, runViaCore, runViaMachine, runViaOptimisedCore)
import Compiler.Test (renderRuns)
import Compiler.Types (Program (..), isBench)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Golden (goldenCase, readCase, readRecorded)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.Golden.Advanced (goldenTest)
import Test.Tasty.HUnit (testCase)
import WasmSpec (runViaWasm, wasmTooOld)

-- | Where the cases live, relative to the package root. Cabal runs the test
-- suite from there.
casesDir :: FilePath
casesDir = "test" </> "cases"

goldenTests :: IO TestTree
goldenTests = do
  -- The WasmGC back end needs tools from flake.nix. Say so once, and leave
  -- it out rather than fail every case with the same message.
  tooOld <- wasmTooOld
  let running = case tooOld of
        Nothing -> machines
        Just _ -> filter ((/= "wasm") . fst) machines
  passing <- group running "passing" "output.txt" mustSucceed
  failing <- group running "failing" "error.txt" mustFail
  pure $
    testGroup "Cases" $
      [passing, failing]
        <> [ testGroup "WasmGC is not checked" [testCase why (pure ())]
           | Just why <- [tooOld]
           ]

-- | Build one group from one directory of cases. A directory with no
-- @input.hnd@ is not a case, so it is skipped.
group ::
  [(String, Input -> IO (Maybe Outcome))] ->
  FilePath ->
  FilePath ->
  (Text -> Outcome -> String) ->
  IO TestTree
group running name recorded check = do
  let dir = casesDir </> name
  entries <- sort <$> listDirectory dir
  cases <- traverse (one running dir recorded check) entries
  pure (testGroup name (catMaybes cases))

one ::
  [(String, Input -> IO (Maybe Outcome))] ->
  FilePath ->
  FilePath ->
  (Text -> Outcome -> String) ->
  FilePath ->
  IO (Maybe TestTree)
one running dir recorded check caseName = do
  hasInput <- doesFileExist inputPath
  isPending <- doesFileExist pendingPath
  -- A passing case with tests records what running them says as well, in
  -- tests.txt beside the answer.
  hasTests <-
    if hasInput && recorded == "output.txt"
      then do
        input <- readCase (dir </> caseName)
        pure $ case link (inputFiles input) (inputEntry input) of
          Right program -> any (not . isBench) (pTests program)
          Left _ -> False
      else pure False
  pure $
    if hasInput
      then
        Just $
          if isPending
            then pendingCase (caseName <> " (pending)") recordedPath produce
            else
              if hasTests
                then
                  testGroup
                    caseName
                    [goldenCase "answer" recordedPath produce, goldenCase "tests" testsPath produceTests]
                else goldenCase caseName recordedPath produce
      else Nothing
  where
    testsPath = dir </> caseName </> "tests.txt"
    produceTests = do
      input <- readCase (dir </> caseName)
      let source = entrySource input
      pure . Just . TE.encodeUtf8 . T.pack $
        either (render source) (renderRuns source) (runTests input)
    inputPath = dir </> caseName </> "input.hnd"
    pendingPath = dir </> caseName </> "PENDING"
    recordedPath = dir </> caseName </> recorded
    produce = do
      input <- readCase (dir </> caseName)
      answer <- everyMachine running check input
      pure (Just (TE.encodeUtf8 (T.pack answer)))

-- | Run the case on every machine and compare.
--
-- @Compiler.steps@ is the reference. Each later stage has to match it on
-- every program, not only on the ones somebody remembered to check, so the
-- comparison lives here rather than in a spec of its own.
--
-- A disagreement is reported in place of an answer. No recorded file can
-- match that text, so the case fails and the report shows every answer. Which
-- machines agree says which pass broke it.
-- | A machine that cannot run a program at all answers 'Nothing', and is
-- left out of the comparison. Only the WasmGC back ends do that, and only
-- when the program answers with something the boundary cannot carry. The
-- recorded @world.wit@ says so for those cases, so nothing goes quiet.
everyMachine ::
  [(String, Input -> IO (Maybe Outcome))] ->
  (Text -> Outcome -> String) ->
  Input ->
  IO String
everyMachine running check input = do
  answers <- catMaybes <$> traverse ask running
  pure $ case answers of
    ((_, reference) : rest)
      | all ((== reference) . snd) rest -> reference
    _ -> "the machines disagree.\n" <> concatMap report answers
  where
    ask (name, machine) = fmap ((,) name . check (entrySource input)) <$> machine input
    report (name, answer) = name <> ":\n" <> indent answer
    indent = unlines . map ("  " <>) . lines

-- | The reference first. The rest are in the order the passes run, so the
-- first one that differs names the pass at fault.
machines :: [(String, Input -> IO (Maybe Outcome))]
machines =
  [ ("reference", pure . Just . run),
    ("core", pure . Just . runViaCore),
    ("optimised core", pure . Just . runViaOptimisedCore),
    ("machine", pure . Just . runViaMachine),
    ("wasm", runViaWasm)
  ]

-- | A case the compiler cannot serve yet. The recorded file says what it
-- must produce once it can.
--
-- The test passes while the two differ, and fails the moment they agree.
-- That is what tells you the work is done. Delete the @PENDING@ file then.
--
-- Recording is off, so @just accept@ cannot overwrite an expectation that
-- was written by hand before the code to meet it existed.
pendingCase :: TestName -> FilePath -> IO (Maybe BS.ByteString) -> TestTree
pendingCase name recordedPath produce =
  goldenTest name (readRecorded recordedPath) produce compareWith (const (pure ()))
  where
    compareWith expected actual
      | expected /= actual = pure Nothing
      | otherwise =
          pure . Just $
            "this case now produces what "
              <> recordedPath
              <> " records. Delete the PENDING file beside it."

-- | A passing case must produce a value. An error is reported in full, so
-- the report says what went wrong, not only that something did.
mustSucceed :: Text -> Outcome -> String
mustSucceed source outcome = case outcome of
  Succeeded {} -> render source outcome
  Failed {} -> "unexpected failure:\n" <> render source outcome

-- | A failing case must produce an error.
mustFail :: Text -> Outcome -> String
mustFail source outcome = case outcome of
  Failed {} -> render source outcome
  Succeeded {} -> "unexpected success:\n" <> render source outcome
