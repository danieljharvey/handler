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
import Compiler.Load (link)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Machine.Rep (Rep (..), caseType, fieldType, repOf)
import Compiler.Machine.Share (shareBlocks)
import Compiler.Machine.Types
import Compiler.Run (Input (..))
import Compiler.Typecheck (typecheckTyped)
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Label (..), Lit (..), PrimOp (..), Ty (..), primOperandTypes, primResultType)
import Data.List (nub, sort, (\\))
import Data.Map qualified as M
import Data.Maybe (catMaybes, listToMaybe)
import Data.Text qualified as T
import Golden (readCase)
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
        input <- readCase (passingDir </> caseName)
        either assertFailure pure (checkSource input)
      else Nothing
  where
    inputPath = passingDir </> caseName </> "input.hnd"

checkSource :: Input -> Either String ()
checkSource input = case link (inputFiles input) (inputEntry input) of
  Left err -> Left ("parse error: " <> show err)
  Right parsed -> case typecheckTyped parsed of
    Left err -> Left ("type error: " <> show err)
    Right (program, _, _) -> case lowerProgram program of
      Left err -> Left ("Core lowering error: " <> show err)
      Right core -> case lowerMachine core of
        Left err -> Left ("machine lowering error: " <> show err)
        -- The program the emitter writes, with its copies of the same
        -- block shared, has to be well formed too.
        Right machine -> case faults machine <> typeFaults machine <> sharedFaults machine of
          [] -> Right ()
          found ->
            Left (unlines found <> "\nin:\n" <> renderMachineProgram machine)

-- | What is wrong once the copies of each block are shared: the same
-- checks, and a block left that is the same as another but for its name.
sharedFaults :: MachineProgram -> [String]
sharedFaults machine =
  map ("shared: " <>) (faults shared <> typeFaults shared)
    <> [ "shared: " <> show (length copies) <> " blocks are still the same"
       | let blocks = [block {bName = ""} | block <- M.elems (mpBlocks shared)],
         let copies = blocks \\ nub blocks,
         not (null copies)
       ]
  where
    shared = shareBlocks machine

-- | Everything wrong with the program, so one run reports all of it.
faults :: MachineProgram -> [String]
faults program =
  [ show blockId <> " " <> bName block <> ": " <> fault
  | (blockId, block) <- M.toList (mpBlocks program),
    fault <- inBody block 0 (bBody block)
  ]
    <> [ "the entry block " <> show (mpEntry program) <> " does not exist"
       | not (M.member (mpEntry program) (mpBlocks program))
       ]
  where
    -- @bound@ is how many locals the block has laid down by this point.
    inBody block bound body = case body of
      BPrim _ operands _ rest ->
        concatMap (operand block bound) operands <> inBody block (bound + 1) rest
      BClosure blockId captures _ rest ->
        target blockId captures
          <> concatMap (operand block bound) captures
          <> inBody block (bound + 1) rest
      -- Both arms start from the same locals, and each lays down its own.
      BRecord fields _ rest ->
        concatMap (operand block bound . snd) fields <> inBody block (bound + 1) rest
      BField record _ _ rest ->
        operand block bound record <> inBody block (bound + 1) rest
      BVariant _ payload _ rest ->
        operand block bound payload <> inBody block (bound + 1) rest
      -- Every arm binds the payload, so each starts one local further on.
      BMatch subject arms ->
        operand block bound subject
          <> concatMap (\(_, _, chosen) -> inBody block (bound + 1) chosen) arms
      BIf condition this that ->
        operand block bound condition
          <> inBody block bound this
          <> inBody block bound that
      BReturn value -> operand block bound value
      BTail fn args -> concatMap (operand block bound) (fn : args)
      -- The callee reads the closure's environment, so only the number of
      -- arguments can be wrong here.
      BCall blockId fn args ->
        concatMap (operand block bound) (fn : args) <> case M.lookup blockId (mpBlocks program) of
          Nothing -> ["calls " <> show blockId <> ", which does not exist"]
          Just callee
            | length (bArgs callee) + 1 == length args -> []
            | otherwise ->
                [ "calls "
                    <> show blockId
                    <> " with "
                    <> show (length args)
                    <> " arguments, but it takes "
                    <> show (length (bArgs callee) + 1)
                ]
      BPerform _ _ arg -> operand block bound arg
      BPush blockId captures rest ->
        target blockId captures
          <> concatMap (operand block bound) captures
          <> inBody block bound rest
      BJoin _ joined (frame, captures) rest ->
        inBody block bound joined
          <> target frame captures
          <> concatMap (operand block bound) captures
          <> inBody block (bound + 1) rest
      BJump value -> operand block bound value
      BHold _ value next -> concatMap (operand block bound) [value, next]
      BPureCall blockId fn args _ (frame, captures) rest ->
        inBody block bound (BCall blockId fn args)
          <> target frame captures
          <> concatMap (operand block bound) captures
          <> inBody block (bound + 1) rest
      BMark handler rest ->
        uncurry target (mhReturn handler)
          <> concatMap (operand block bound) (maybe [] pure (mhState handler))
          <> concatMap (operand block bound) (snd (mhReturn handler))
          <> concatMap clause (mhClauses handler)
          <> inBody block bound rest
        where
          clause (_, blockId, captures) =
            target blockId captures <> concatMap (operand block bound) captures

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

    operand block bound = \case
      OEnv index
        | index >= bEnvSize block ->
            ["env" <> show index <> " is outside an environment of " <> show (bEnvSize block)]
      OLocal index
        | index >= bound ->
            ["local" <> show index <> " is read before it is bound"]
      OArg index
        | index >= length (bArgs block) ->
            ["arg" <> show index <> " is past the " <> show (length (bArgs block)) <> " the block takes"]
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
      BPureCall _ _ _ ty _ rest -> inBody block (locals <> [ty]) rest
      BJoin ty joined _ rest -> inBody block locals joined <> inBody block (locals <> [ty]) rest
      _ -> []

    agrees what label@(Label name) look whole ty = case whole of
      Nothing -> []
      Just wholeType -> case look wholeType label of
        Just found | found == rep ty -> []
        found ->
          [ what
              <> " "
              <> T.unpack name
              <> " is recorded as "
              <> show (rep ty)
              <> " but its type says "
              <> show found
          ]

    -- + - * / and the comparisons take two floats or two Int64s as well
    -- as two ints, and % two Int64s.
    primFaults block locals op operands ty
      | op `elem` [PAdd, PSub, PMul, PDiv, PMod, PLess, PGreater, PLessEq, PGreaterEq],
        Just wide <- repAt block locals =<< listToMaybe operands,
        wide `elem` [RFloat, RInt64] =
          expect ("what " <> show op <> " answers") (if op `elem` [PAdd, PSub, PMul, PDiv, PMod] then wide else RBool) (Just (rep ty))
            <> concat [expect ("an operand of " <> show op) wide (repAt block locals given) | given <- operands]
    -- to_float takes an Int64 as well as an int.
    primFaults block locals PToFloat [n] ty
      | Just RInt64 <- repAt block locals n = expect "what PToFloat answers" RFloat (Just (rep ty))
    primFaults block locals op operands ty =
      expectSome ("what " <> show op <> " answers") (surfaceRep (primResultType op)) (Just (rep ty))
        <> case primOperandTypes op of
          Just wanted ->
            concat
              [ expectSome ("an operand of " <> show op) (surfaceRep want) (repAt block locals given)
              | (want, given) <- zip wanted operands
              ]
          -- @==@ takes any one type the typechecker could name. Two of a
          -- type the machine does not know are a generic function's Eq,
          -- which $same compares by looking at them.
          Nothing -> case map (repAt block locals) operands of
            [Just left, Just right]
              | left /= right ->
                  ["== compares " <> show left <> " with " <> show right]
            _ -> []

    -- An array operator's a is any type, so it may be any rep.
    expectSome what = maybe (const []) (expect what)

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
      OArg index -> listToMaybe (drop index (bArgs block))
      OState -> Nothing
      OSelf -> Nothing
      OCont -> Nothing
      OCode _ -> Nothing

    litType = \case
      LInt _ -> TypeInt
      LBool _ -> TypeBool
      LString _ -> TypeString
      LChar _ -> TypeChar
      LFloat _ -> TypeFloat
      LInt64 _ -> TypeInt64
      LUnit -> TypeUnit

    surfaceRep = \case
      TInt -> Just RInt
      TBool -> Just RBool
      TString -> Just RString
      TChar -> Just RInt
      TFloat -> Just RFloat
      TInt64 -> Just RInt64
      TUnit -> Just RUnit
      TVar _ -> Nothing
      _ -> Just RRef
