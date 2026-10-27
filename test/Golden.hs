-- | Comparing what a case produced with what is recorded.
--
-- Two specs record files beside a case: "GoldenSpec" the answer, and
-- "ComponentSpec" the WIT world. They share the rule that a missing file is
-- a failure rather than a pass, so nothing is ever recorded by accident.
module Golden (goldenCase, readRecorded, difference, readCase) where

import Compiler.Load (tidy)
import Compiler.Run (Input (..))
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (fromMaybe)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath (takeExtension, (</>))
import Test.Tasty
import Test.Tasty.Golden.Advanced (goldenTest)

-- | A missing recorded file is 'Nothing'. That is a failure, not a pass, so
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

-- | A case's files: @input.hnd@, which the build starts from, and every
-- other @.hnd@ file in its directory or below, which it may import.
readCase :: FilePath -> IO Input
readCase dir = do
  paths <- below ""
  files <- traverse (\path -> (,) (tidy path) . TE.decodeUtf8 <$> BS.readFile (dir </> path)) paths
  pure (Input "input.hnd" (M.fromList files))
  where
    below at = do
      entries <- sort <$> listDirectory (dir </> at)
      concat
        <$> traverse
          ( \entry -> do
              let path = if null at then entry else at </> entry
              isDir <- doesDirectoryExist (dir </> path)
              if isDir
                then below path
                else pure [path | takeExtension path == ".hnd"]
          )
          entries

readRecorded :: FilePath -> IO (Maybe BS.ByteString)
readRecorded path = do
  present <- doesFileExist path
  if present then Just <$> BS.readFile path else pure Nothing

-- | Both texts in full. A recorded file is a handful of lines, so this says
-- more than a diff would.
difference :: BS.ByteString -> BS.ByteString -> String
difference expected actual =
  "recorded:\n" <> indent expected <> "produced:\n" <> indent actual
  where
    indent = unlines . map ("  " <>) . lines . T.unpack . TE.decodeUtf8
