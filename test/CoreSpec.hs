{-# LANGUAGE OverloadedStrings #-}

-- | The differential test: the Core machine must agree with the reference.
--
-- Every program under @test/cases/passing@ is run twice, once by
-- @Compiler.steps@ and once by the Core machine, and the two answers must
-- render the same. @Compiler.steps@ is the reference forever, so this is the
-- test that says whether the lowering is right.
--
-- The corpus is the case directory, so a new case joins this test with no
-- Haskell and no recompilation.
module CoreSpec (coreTests, freeVarTests) where

import Compiler.Core.Free (freeVars, freeVarsOfLambda, freeVarsOfRecursive)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Core.Types
import Compiler.Run (render, run, runViaCore)
import Compiler.Types (Span)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Maybe (catMaybes)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import Parser (parseProgram)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

passingDir :: FilePath
passingDir = "test" </> "cases" </> "passing"

coreTests :: IO TestTree
coreTests = do
  entries <- sort <$> listDirectory passingDir
  cases <- traverse one entries
  pure (testGroup "Core agrees with the reference machine" (catMaybes cases))

one :: FilePath -> IO (Maybe TestTree)
one caseName = do
  present <- doesFileExist inputPath
  pure $
    if present
      then Just . testCase caseName $ do
        source <- readUtf8 inputPath
        render source (runViaCore source) @?= render source (run source)
      else Nothing
  where
    inputPath = passingDir </> caseName </> "input.hnd"

readUtf8 :: FilePath -> IO Text
readUtf8 path = TE.decodeUtf8 <$> BS.readFile path

-------------------------------------------------------------------------------
-- free variables
-------------------------------------------------------------------------------

-- | Phase 4 turns a lambda into @MkClosure code_id [free vars]@, so the set
-- has to be right before that pass is written.
freeVarTests :: TestTree
freeVarTests =
  testGroup
    "Free variables"
    [ testCase "A closed term has none" $
        freeIn "(\\x -> x) 1" @?= [],
      testCase "A lambda does not capture its own parameter" $
        capturedBy "\\x -> x" @?= [],
      testCase "A lambda captures what it uses from outside" $
        capturedBy "let y = 1 in \\x -> y" @?= ["y"],
      testCase "A let binder is not free in its own body" $
        freeIn "let a = 1 in a" @?= [],
      testCase "A recursive function does not capture its own name" $
        capturedBy "let rec f x = f x in f" @?= [],
      testCase "A recursive function still captures the rest" $
        capturedBy "let y = 1 in let rec f x = f y in f" @?= ["y"]
    ]

-- | The free names of the whole program.
freeIn :: Text -> [String]
freeIn = hints freeVars

-- | The names the first function in the program has to capture.
capturedBy :: Text -> [String]
capturedBy = hints (\core -> maybe mempty id (captured core))

captured :: Core a -> Maybe (S.Set Name)
captured (Core _ body) = case body of
  CLam param lambdaBody -> Just (freeVarsOfLambda param lambdaBody)
  CLetRec self param lambdaBody letBody ->
    Just (freeVarsOfRecursive self param lambdaBody) `orElse` captured letBody
  CLet _ bound letBody -> captured bound `orElse` captured letBody
  CIf _ this that -> captured this `orElse` captured that
  CHandle handleBody _ -> captured handleBody
  _ -> Nothing
  where
    orElse (Just a) _ = Just a
    orElse Nothing b = b

hints :: (Core Span -> S.Set Name) -> Text -> [String]
hints f source = case parseProgram source of
  Left err -> ["parse error: " <> show err]
  Right program -> case lowerProgram program of
    Left err -> ["lowering error: " <> show err]
    Right core -> sort (map nameHint (S.toList (f (cpBody core))))
