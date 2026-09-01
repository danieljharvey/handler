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

import Compiler.Run (Outcome (..), render, run, runViaCore, runViaMachine)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Maybe (catMaybes, fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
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
  [(String, Text -> IO Outcome)] ->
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
  [(String, Text -> IO Outcome)] ->
  FilePath ->
  FilePath ->
  (Text -> Outcome -> String) ->
  FilePath ->
  IO (Maybe TestTree)
one running dir recorded check caseName = do
  hasInput <- doesFileExist inputPath
  isPending <- doesFileExist pendingPath
  pure $
    if hasInput
      then
        Just $
          if isPending
            then pendingCase (caseName <> " (pending)") recordedPath produce
            else goldenCase caseName recordedPath produce
      else Nothing
  where
    inputPath = dir </> caseName </> "input.hnd"
    pendingPath = dir </> caseName </> "PENDING"
    recordedPath = dir </> caseName </> recorded
    produce = do
      source <- readUtf8 inputPath
      answer <- everyMachine running check source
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
everyMachine ::
  [(String, Text -> IO Outcome)] ->
  (Text -> Outcome -> String) ->
  Text ->
  IO String
everyMachine running check source = do
  answers <- traverse ask running
  pure $ case answers of
    ((_, reference) : rest)
      | all ((== reference) . snd) rest -> reference
    _ -> "the machines disagree.\n" <> concatMap report answers
  where
    ask (name, machine) = (,) name . check source <$> machine source
    report (name, answer) = name <> ":\n" <> indent answer
    indent = unlines . map ("  " <>) . lines

-- | The reference first. The rest are in the order the passes run, so the
-- first one that differs names the pass at fault.
machines :: [(String, Text -> IO Outcome)]
machines =
  [ ("reference", pure . run),
    ("core", pure . runViaCore),
    ("machine", pure . runViaMachine),
    ("wasm", runViaWasm)
  ]

-- | Compare what the case produced with what is recorded.
--
-- A missing recorded file is 'Nothing'. That is a failure, not a pass, so
-- nobody records a result by accident. @--accept@ reads the recorded value
-- too, so the check has to live in the comparison and not in the read.
goldenCase :: TestName -> FilePath -> IO (Maybe BS.ByteString) -> TestTree
goldenCase name recordedPath produce =
  goldenTest name (readRecorded recordedPath) produce compareWith update
  where
    update = maybe (pure ()) (BS.writeFile recordedPath)
    compareWith Nothing _ =
      pure . Just $
        recordedPath <> " does not exist. Run `just accept` to record it."
    compareWith (Just expected) actual
      | Just expected == actual = pure Nothing
      | otherwise = pure (Just (difference expected (fromMaybe mempty actual)))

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

readRecorded :: FilePath -> IO (Maybe BS.ByteString)
readRecorded path = do
  present <- doesFileExist path
  if present then Just <$> BS.readFile path else pure Nothing

-- | Both texts in full. A case file is a handful of lines, so this says more
-- than a diff would.
difference :: BS.ByteString -> BS.ByteString -> String
difference expected actual =
  "recorded:\n"
    <> indent expected
    <> "produced:\n"
    <> indent actual
  where
    indent = unlines . map ("  " <>) . lines . T.unpack . TE.decodeUtf8

readUtf8 :: FilePath -> IO Text
readUtf8 path = TE.decodeUtf8 <$> BS.readFile path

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
