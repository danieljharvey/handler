-- | The snake game in @examples/snake@, which is a program written to be
-- played and not to check one thing. A change to the compiler that breaks it
-- is found here: every test its files hold has to pass, and it has to build
-- all the way to a component and its world.
module SnakeSpec (snakeTests) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Load (readFiles, tidy)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Run (Input (..), entrySource, frontEnd, render, runTests)
import Compiler.Test (Check (..), End (..), TestRun (..), Verdict (..), renderRuns)
import Compiler.Typecheck.Types (Typed (..))
import Compiler.Types (Expr (..), Program (..), typeTable)
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule)
import Compiler.Wasm.Wit (witWorld)
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy qualified as L
import Data.List (sort)
import System.Directory (listDirectory)
import System.FilePath (takeExtension, (</>))
import Test.Tasty
import Test.Tasty.HUnit

game :: FilePath
game = "examples" </> "snake"

snakeTests :: IO TestTree
snakeTests = do
  files <- filter ((== ".hnd") . takeExtension) . sort <$> listDirectory game
  pure $
    testGroup
      "The snake game"
      ( [testCase ("tests in " <> file) (testsPass (game </> file)) | file <- files]
          <> [testCase "builds to a component" (builds (game </> "main.hnd"))]
      )

inputOf :: FilePath -> IO Input
inputOf path = Input (tidy path) <$> readFiles path

testsPass :: FilePath -> Assertion
testsPass path = do
  input <- inputOf path
  let source = entrySource input
  case runTests input of
    Left outcome -> assertFailure (render source outcome)
    Right runs
      | all passed runs -> pure ()
      | otherwise -> assertFailure (renderRuns source runs)
  where
    passed run =
      all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks run)
        && case runEnd run of
          Finished -> True
          _ -> False

builds :: FilePath -> Assertion
builds path = do
  input <- inputOf path
  case frontEnd input of
    Left outcome -> assertFailure (render (entrySource input) outcome)
    Right (program, answerType, imports) -> do
      core <- either (assertFailure . show) pure (lowerProgram program)
      machine <- either (assertFailure . show) pure (lowerMachine core)
      answer <-
        maybe (assertFailure "the score cannot cross") pure $
          answerOf (typeTable (pTypes program)) answerType
      world <-
        either (assertFailure . show) pure $
          witWorld (typedSpan (exprAnn (pBody program))) answerType (pTypes program) (pDecls program) imports
      assertBool "a world" (not (null world))
      assertBool "a module" (L.length (B.toLazyByteString (emitModule (Component imports) answer machine)) > 0)
