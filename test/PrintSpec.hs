-- | The printer, checked against the case files.
--
-- Every case file is what "Compiler.Print" prints for it. That keeps the
-- corpus in one layout, and it also means the printer is exercised by every
-- program in the suite rather than by examples written for it.
--
-- Run @just format@ when this fails. It rewrites the files.
module PrintSpec (printTests, formatted) where

import Compiler.Load (Files, parseFile)
import Compiler.Print (printProgram)
import Compiler.Run (Input (..))
import Compiler.Types (Program, Span)
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (catMaybes)
import Data.Text qualified as T
import Golden (readCase)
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
  if hasInput
    then do
      input <- readCase (dir </> caseName)
      let files = inputFiles input
      pure . Just $
        testGroup caseName [testCase file (check (dir </> caseName) files file) | file <- M.keys files]
    else pure Nothing

-- | Every file of a case, a library as much as the file a build starts from.
-- A file is read with the files it imports, because what it imports says
-- how its body parses.
--
-- A case that does not parse has no tree to print, so it is left alone.
check :: FilePath -> Files -> FilePath -> Assertion
check dir files file = case parseFile files file of
  Left _ -> pure ()
  Right program -> formatted (dir </> file) files file program

-- | A file is what the printer prints for it, and printing that again gives
-- the same text. The path is what a message calls the file.
formatted :: FilePath -> Files -> FilePath -> Program Span -> Assertion
formatted path files file program = do
  let source = M.findWithDefault mempty file files
      printed = printProgram source program
  assertEqual (path <> " is not formatted. Run `just format`.") (T.unpack source) printed
  case parseFile (M.insert file (T.pack printed) files) file of
    Left _ -> assertFailure (path <> ": what the printer wrote does not parse")
    Right again ->
      assertEqual
        (path <> ": printing twice gives something else")
        printed
        (printProgram (T.pack printed) again)
