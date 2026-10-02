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
--
-- And every type a block records has to agree with what reads it: a
-- primitive's operands are what it takes, a condition is a bool, and a field
-- or a payload has the type its record or variant says. Code generation
-- picks a value's form from these types, so a wrong one would be a wrong
-- program that still gives the right answer on a machine that ignores them.
module MachineSpec (machineTests) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Machine.Rep (Rep (..), caseType, fieldType, repOf)
import Compiler.Machine.Types
import Compiler.Typecheck (typecheckTyped)
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Label (..), Lit (..), Ty (..), primOperandTypes, primResultType)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (catMaybes, listToMaybe)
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
  Right parsed -> case typecheckTyped parsed of
    Left err -> Left ("type error: " <> show err)
    Right (program, _, _) -> case lowerProgram program of
      Left err -> Left ("Core lowering error: " <> show err)
      Right core -> case lowerMachine core of
        Left err -> Left ("machine lowering error: " <> show err)
        Right machine -> case faults machine <> typeFaults machine of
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
      BPrim _ operands _ rest ->
        concatMap (operand envSize bound) operands <> inBody envSize (bound + 1) rest
      BClosure blockId captures _ rest ->
        target blockId captures
          <> concatMap (operand envSize bound) captures
          <> inBody envSize (bound + 1) rest
      -- Both arms start from the same locals, and each lays down its own.
      BRecord fields _ rest ->
        concatMap (operand envSize bound . snd) fields <> inBody envSize (bound + 1) rest
      BField record _ _ rest ->
        operand envSize bound record <> inBody envSize (bound + 1) rest
      BVariant _ payload _ rest ->
        operand envSize bound payload <> inBody envSize (bound + 1) rest
      -- Every arm binds the payload, so each starts one local further on.
      BMatch subject arms ->
        operand envSize bound subject
          <> concatMap (\(_, _, chosen) -> inBody envSize (bound + 1) chosen) arms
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

-- | Every type the program records that disagrees with what reads it.
--
-- A value the block cannot name the type of, its continuation or itself,
-- is not checked.
typeFaults :: MachineProgram -> [String]
typeFaults program =
  [ show blockId <> " " <> bName block <> ": " <> fault
  | (blockId, block) <- M.toList (mpBlocks program),
    fault <- inBody block [] (bBody block)
  ]
  where
    table = mpTypes program
    rep = repOf table

    -- @locals@ is the type of every local laid down so far, in order.
    inBody block locals body = case body of
      BPrim op operands ty rest ->
        primFaults block locals op operands ty <> inBody block (locals <> [ty]) rest
      BClosure _ _ ty rest -> inBody block (locals <> [ty]) rest
      BRecord _ ty rest -> inBody block (locals <> [ty]) rest
      BField record label ty rest ->
        agrees "field" label (fieldType table) (typeOf block locals record) ty
          <> inBody block (locals <> [ty]) rest
      BVariant _ _ ty rest -> inBody block (locals <> [ty]) rest
      BMatch subject arms ->
        concat
          [ agrees "case" label (caseType table) (typeOf block locals subject) ty
              <> inBody block (locals <> [ty]) chosen
          | (label, ty, chosen) <- arms
          ]
      BIf condition this that ->
        expect "a condition" RBool (repAt block locals condition)
          <> inBody block locals this
          <> inBody block locals that
      BPush _ _ rest -> inBody block locals rest
      BMark _ rest -> inBody block locals rest
      _ -> []

    agrees what label@(Label name) look whole ty = case whole of
      Nothing -> []
      Just wholeType -> case look wholeType label of
        Just found | found == rep ty -> []
        found ->
          [ what
              <> " "
              <> name
              <> " is recorded as "
              <> show (rep ty)
              <> " but its type says "
              <> show found
          ]

    primFaults block locals op operands ty =
      expect ("what " <> show op <> " answers") (surfaceRep (primResultType op)) (Just (rep ty))
        <> case primOperandTypes op of
          Just wanted ->
            concat
              [ expect ("an operand of " <> show op) (surfaceRep want) (repAt block locals given)
              | (want, given) <- zip wanted operands
              ]
          -- @==@ takes any one type the typechecker could name.
          Nothing -> case map (repAt block locals) operands of
            [Just left, Just right]
              | left /= right || left == RAny ->
                  ["== compares " <> show left <> " with " <> show right]
            _ -> []

    expect what wanted = \case
      Just found
        | found /= wanted ->
            [what <> " should be " <> show wanted <> " but is " <> show found]
      _ -> []

    repAt block locals operand' = rep <$> typeOf block locals operand'

    typeOf block locals = \case
      OLit lit -> Just (litType lit)
      OParam -> Just (bParam block)
      OEnv index -> listToMaybe (drop index (bEnv block))
      OLocal index -> listToMaybe (drop index locals)
      OSelf -> Nothing
      OCont -> Nothing

    litType = \case
      LInt _ -> TypeInt
      LBool _ -> TypeBool
      LString _ -> TypeString
      LUnit -> TypeUnit

    surfaceRep = \case
      TInt -> RInt
      TBool -> RBool
      TString -> RString
      TUnit -> RUnit
      _ -> RRef
