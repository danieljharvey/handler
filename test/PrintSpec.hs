-- | The printer, checked against the case files.
--
-- Every case file is what "Compiler.Print" prints for it. That keeps the
-- corpus in one layout, and it also means the printer is exercised by every
-- program in the suite rather than by examples written for it.
--
-- Run @just format@ when this fails. It rewrites the files.
module PrintSpec (printTests) where

import Compiler.Print (printProgram)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Parser (parseProgram)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

casesDir :: FilePath
casesDir = "test" </> "cases"

printTests :: IO TestTree
printTests = do
  groups <- traverse group ["passing", "failing"]
  pure (testGroup "Printing" groups)

group :: FilePath -> IO TestTree
group name = do
  let dir = casesDir </> name
  entries <- sort <$> listDirectory dir
  cases <- traverse (one dir) entries
  pure (testGroup name (catMaybes cases))

one :: FilePath -> FilePath -> IO (Maybe TestTree)
one dir caseName = do
  let path = dir </> caseName </> "input.hnd"
  hasInput <- doesFileExist path
  pure $
    if hasInput
      then Just (testCase caseName (check path))
      else Nothing

-- | A case that does not parse has no tree to print, so it is left alone.
check :: FilePath -> Assertion
check path = do
  source <- readUtf8 path
  case parseProgram source of
    Left _ -> pure ()
    Right program -> do
      let printed = printProgram source program
      assertEqual (path <> " is not formatted. Run `just format`.") (T.unpack source) printed
      case parseProgram (T.pack printed) of
        Left _ -> assertFailure (path <> ": what the printer wrote does not parse")
        Right again ->
          assertEqual
            (path <> ": printing twice gives something else")
            printed
            (printProgram (T.pack printed) again)

readUtf8 :: FilePath -> IO Text
readUtf8 path = TE.decodeUtf8 <$> BS.readFile path
