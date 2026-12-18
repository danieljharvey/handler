-- | The programs in @examples@, which are written to be played and not to
-- check one thing. A change to the compiler that breaks one is found here.
--
-- Every file in every example is checked three ways: it typechecks and every
-- test it holds passes, it is in the layout "Compiler.Print" gives, and a
-- file that ends in something to run builds all the way to a component and
-- its world. A new example is checked as soon as its folder exists.
--
-- A file's tests run the way @--test@ runs them: as one WasmGC module,
-- inside the compiler, with anything that fails run again on the reference
-- machine for its report. See 'runTestsCachedWith'. Nothing is kept from
-- one run to the next.
module ExamplesSpec (exampleTests) where

import Compiler.Cache (noCache)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Load (Files, parseFile, readFiles, renderLoadError, tidy)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Run (Input (..), entrySource, frontEnd, preparedSuite, render)
import Compiler.Test (Check (..), End (..), TestRun (..), Verdict (..), newCases, preparedTitle, renderRuns, runTestsCachedWith)
import Compiler.Typecheck.Types (Typed (..))
import Compiler.Types (Expr (..), Program (..), typeTable)
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule)
import Compiler.Wasm.Wit (witWorld)
import Control.Monad (filterM)
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy qualified as L
import Data.List (sort)
import PrintSpec (formatted)
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath (takeExtension, (</>))
import Test.Tasty
import Test.Tasty.HUnit

examplesDir :: FilePath
examplesDir = "examples"

exampleTests :: IO TestTree
exampleTests = do
  names <- sort <$> listDirectory examplesDir
  folders <- filterM (doesDirectoryExist . (examplesDir </>)) names
  testGroup "Examples" <$> traverse example folders

-- | One example: a group for each of its files, by its path inside it.
example :: FilePath -> IO TestTree
example name = do
  files <- sourcesIn (examplesDir </> name)
  groups <- traverse file files
  pure (testGroup name groups)
  where
    file path = do
      files <- readFiles path
      let program = parseFile files (tidy path)
          failed = renderLoadError (entrySource (Input (tidy path) files))
      pure . testGroup (drop (length (examplesDir </> name) + 1) path) $
        [ testsPass path files,
          testCase "is formatted" (either (assertFailure . failed) (formatted path files (tidy path)) program)
        ]
          <> [testCase "builds to a component" (builds path files) | Right p <- [program], pEntry p]

-- | Every source file in a folder and below it.
sourcesIn :: FilePath -> IO [FilePath]
sourcesIn dir = do
  entries <- sort <$> listDirectory dir
  concat
    <$> traverse
      ( \entry -> do
          let path = dir </> entry
          folder <- doesDirectoryExist path
          if folder
            then sourcesIn path
            else pure [path | takeExtension path == ".hnd"]
      )
      entries

-- | Every test the file holds, each a case of its own, named by its title.
-- They run once, together, and each case reads its own result, so each
-- says which test it is. One more case says they ran on Wasm, so a harness
-- that quietly fell back to the reference machine is found.
testsPass :: FilePath -> Files -> TestTree
testsPass path files =
  case preparedSuite input of
    Left outcome -> testCase "its tests pass" (assertFailure (render source outcome))
    Right (_, []) -> testGroup "its tests pass" []
    Right (program, prepared) ->
      withResource (runTestsCachedWith newCases noCache "compiler" program prepared) (const (pure ())) $ \ran ->
        testGroup "its tests pass" $
          testCase "on wasm" (ran >>= \(_, _, note) -> assertEqual "why Wasm stopped" Nothing note)
            : [testCase (preparedTitle p) (one i ran) | (i, p) <- zip [0 :: Int ..] prepared]
  where
    input = Input (tidy path) files
    source = entrySource input
    one i ran = do
      (results, _, _) <- ran
      case drop i results of
        ((run, _) : _) -> if passed run then pure () else assertFailure (renderRuns source [run])
        [] -> assertFailure "no result"
    passed run =
      all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks run)
        && case runEnd run of
          Finished -> True
          _ -> False

builds :: FilePath -> Files -> Assertion
builds path files = do
  let input = Input (tidy path) files
  case frontEnd input of
    Left outcome -> assertFailure (render (entrySource input) outcome)
    Right (program, answerType, imports) -> do
      core <- either (assertFailure . show) pure (lowerProgram program)
      machine <- either (assertFailure . show) pure (lowerMachine core)
      answer <-
        maybe (assertFailure "the answer cannot cross the boundary") pure $
          answerOf (typeTable (pTypes program)) answerType
      world <-
        either (assertFailure . show) pure $
          witWorld (typedSpan (exprAnn (pBody program))) answerType (pTypes program) (pDecls program) imports Nothing
      assertBool "a world" (not (null world))
      assertBool "a module" (L.length (B.toLazyByteString (emitModule (Component imports Nothing) answer machine)) > 0)
