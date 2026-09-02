{-# LANGUAGE OverloadedStrings #-}

-- | The defunctionalised code must be well formed.
--
-- A case file says the machine gives the right answer. It cannot say that
-- every offset is in range, and a program can give the right answer while
-- holding an offset that only a different input would reach.
--
-- So every program in the corpus is lowered and checked:
--
-- * every block a body names exists;
-- * every capture list is as long as the block it feeds expects;
-- * every @OEnv@ index is inside the block's environment;
-- * every @OLocal@ index names a local the block has already bound.
module MachineSpec (machineTests) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Machine.Types
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import Parser (parseProgram)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

passingDir :: FilePath
passingDir = "test" </> "cases" </> "passing"

machineTests :: IO TestTree
machineTests = do
  entries <- sort <$> listDirectory passingDir
  cases <- traverse one entries
  pure (testGroup "Defunctionalised code is well formed" (catMaybes cases))

one :: FilePath -> IO (Maybe TestTree)
one caseName = do
  present <- doesFileExist inputPath
  pure $
    if present
      then Just . testCase caseName $ do
        source <- TE.decodeUtf8 <$> BS.readFile inputPath
        either assertFailure pure (checkSource source)
      else Nothing
  where
    inputPath = passingDir </> caseName </> "input.hnd"

checkSource :: Text -> Either String ()
checkSource source = case parseProgram source of
  Left err -> Left ("parse error: " <> show err)
  Right program -> case lowerProgram program of
    Left err -> Left ("Core lowering error: " <> show err)
    Right core -> case lowerMachine core of
      Left err -> Left ("machine lowering error: " <> show err)
      Right machine -> case faults machine of
        [] -> Right ()
        found ->
          Left (unlines found <> "\nin:\n" <> renderMachineProgram machine)

-- | Everything wrong with the program, so one run reports all of it.
faults :: MachineProgram -> [String]
faults program =
  [ show blockId <> " " <> bName block <> ": " <> fault
  | (blockId, block) <- M.toList (mpBlocks program),
    fault <- inBody (bEnvSize block) 0 (bBody block)
  ]
    <> [ "the entry block " <> show (mpEntry program) <> " does not exist"
       | not (M.member (mpEntry program) (mpBlocks program))
       ]
  where
    -- @envSize@ is what this block captured, @bound@ how many locals it has
    -- laid down by this point.
    inBody envSize bound body = case body of
      BPrim _ operands rest ->
        concatMap (operand envSize bound) operands <> inBody envSize (bound + 1) rest
      BClosure blockId captures rest ->
        target blockId captures
          <> concatMap (operand envSize bound) captures
          <> inBody envSize (bound + 1) rest
      -- Both arms start from the same locals, and each lays down its own.
      BRecord fields rest ->
        concatMap (operand envSize bound . snd) fields <> inBody envSize (bound + 1) rest
      BField record _ rest ->
        operand envSize bound record <> inBody envSize (bound + 1) rest
      BVariant _ payload rest ->
        operand envSize bound payload <> inBody envSize (bound + 1) rest
      -- Every arm binds the payload, so each starts one local further on.
      BMatch subject arms ->
        operand envSize bound subject
          <> concatMap (inBody envSize (bound + 1) . snd) arms
      BIf condition this that ->
        operand envSize bound condition
          <> inBody envSize bound this
          <> inBody envSize bound that
      BReturn value -> operand envSize bound value
      BTail fn arg -> concatMap (operand envSize bound) [fn, arg]
      BPerform _ _ arg -> operand envSize bound arg
      BPush blockId captures rest ->
        target blockId captures
          <> concatMap (operand envSize bound) captures
          <> inBody envSize bound rest
      BMark handler rest ->
        uncurry target (mhReturn handler)
          <> concatMap (operand envSize bound) (snd (mhReturn handler))
          <> concatMap clause (mhClauses handler)
          <> inBody envSize bound rest
        where
          clause (_, blockId, captures) =
            target blockId captures <> concatMap (operand envSize bound) captures

    target blockId captures = case M.lookup blockId (mpBlocks program) of
      Nothing -> ["names " <> show blockId <> ", which does not exist"]
      Just block
        | bEnvSize block == length captures -> []
        | otherwise ->
            [ "hands "
                <> show blockId
                <> " "
                <> show (length captures)
                <> " values, but it takes "
                <> show (bEnvSize block)
            ]

    operand envSize bound = \case
      OEnv index
        | index >= envSize ->
            ["env" <> show index <> " is outside an environment of " <> show envSize]
      OLocal index
        | index >= bound ->
            ["local" <> show index <> " is read before it is bound"]
      _ -> []
