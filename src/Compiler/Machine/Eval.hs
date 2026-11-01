-- | The defunctionalised machine.
--
-- This is the machine the WasmGC backend transcribes. Nothing here looks a
-- name up. A value comes from a fixed offset in the closure environment, a
-- fixed offset in the block's own locals, or one of three registers: the
-- incoming value, the closure being run, and the continuation a handler
-- clause was given.
--
-- A closure and a return frame are the same thing: a block plus a vector of
-- values. That is what makes the frame variants per-program instead of
-- built in.
--
-- 'MKont' is a persistent list, so a multi-shot resume copies one pointer.
-- The rule from phase 0 of the roadmap still holds here.
module Compiler.Machine.Eval
  ( MValue (..),
    MFrame (..),
    MKont,
    MActivation (..),
    MState (..),
    MStep (..),
    machineSteps,
    machineStepsPrintWriter,
    entryState,
  )
where

import Compiler.Machine.Types
import Compiler.Types
import Data.Foldable (toList)
import Data.List (find, intercalate)
import Data.Map qualified as M
import Data.Sequence (Seq, (|>))
import Data.Sequence qualified as Seq
import Data.Text (Text)
import Data.Text qualified as T

data MValue
  = MLit Lit
  | MClosure BlockId (Seq MValue)
  | MRecord [(Label, MValue)]
  | MVariant Label MValue
  | MArray (Seq MValue)
  | MCont MKont
  | -- | A continuation of a handler that holds a value, given what to
    -- resume with and waiting for the value to hold next.
    MResume MKont MValue
  deriving (Eq, Ord)

instance Show MValue where
  show (MLit lit) = show lit
  show MClosure {} = "MClosure"
  show (MVariant (Label name) payload) = T.unpack name <> " " <> show payload
  show (MRecord fields) =
    "{" <> intercalate ", " [T.unpack name <> ": " <> show v | (Label name, v) <- fields] <> "}"
  show (MArray values) = "[" <> intercalate ", " (map show (toList values)) <> "]"
  show (MCont _) = "MCont"
  show MResume {} = "MResume"

-- | A handler, with its captures already taken.
data MRuntimeHandler = MRuntimeHandler
  { rhEffect :: Effect,
    rhReturn :: (BlockId, Seq MValue),
    rhClauses :: [(Operation, BlockId, Seq MValue)],
    rhInPlace :: [Operation],
    -- | What the handler holds now, if it holds anything.
    rhState :: Maybe MValue
  }
  deriving (Eq, Ord, Show)

data MFrame
  = MFReturn BlockId (Seq MValue)
  | MFMark MRuntimeHandler
  deriving (Eq, Ord, Show)

type MKont = [MFrame]

-- | The registers a block reads, plus the two vectors.
data MActivation = MActivation
  { acParam :: MValue,
    acSelf :: Maybe MValue,
    acCont :: Maybe MValue,
    acEnv :: Seq MValue,
    acLocals :: Seq MValue,
    -- | The arguments after the first, in a block that takes several.
    acArgs :: Seq MValue,
    -- | Where a 'BJump' goes: the frame block of the innermost join, and what
    -- it captured.
    acJoin :: Maybe (BlockId, Seq MValue)
  }
  deriving (Eq, Ord, Show)

data MState
  = MExec Body MActivation MKont
  | MRet MValue MKont
  deriving (Eq, Ord, Show)

data MStep
  = MMore MState
  | MDone MValue
  | MBlocked Effect Operation MValue MKont
  | MStuck String
  deriving (Eq, Ord, Show)

-- | The state that runs a whole program. The entry block takes nothing, so
-- its registers are never read.
entryState :: MachineProgram -> Either String MState
entryState program = case M.lookup (mpEntry program) (mpBlocks program) of
  Nothing -> Left ("no entry block " <> show (mpEntry program))
  Just block -> Right (MExec (bBody block) (MActivation (MLit LUnit) Nothing Nothing mempty mempty mempty Nothing) [])

machineSteps :: MachineProgram -> MState -> MStep
machineSteps program state = case machineStep program state of
  MMore next -> machineSteps program next
  other -> other

-- | The same host handler for @print@ that the other two machines use.
machineStepsPrintWriter :: MachineProgram -> MState -> ([String], MStep)
machineStepsPrintWriter program state =
  let (writer, result) = go [] state in (reverse writer, result)
  where
    go writer state' = case machineSteps program state' of
      MBlocked _ operation value frames
        | isHostDiscard operation ->
            go writer (MRet (MLit LUnit) frames)
        | Just answer <- hostReads operation ->
            go writer (MRet (MLit answer) frames)
        | isHostPrint operation ->
            go (printed value : writer) (MRet (MLit LUnit) frames)
      other -> (writer, other)

-------------------------------------------------------------------------------
-- one step
-------------------------------------------------------------------------------

-- | A host writes the text of a string, not the way it is written in source.
compared :: MValue -> Either MValue Compared
compared (MLit lit) = Right (ComparedLit lit)
compared (MRecord fields) =
  ComparedRecord <$> traverse (\(label, held) -> (,) label <$> compared held) fields
compared (MVariant label payload) = ComparedVariant label <$> compared payload
compared (MArray values) = ComparedArray <$> traverse compared (toList values)
compared other = Left other

printed :: MValue -> String
printed (MLit lit) = printedForm lit
printed other = show other

machineStep :: MachineProgram -> MState -> MStep
machineStep program (MExec body act k) = case body of
  BPrim op operands _ rest
    | isValuePrim op -> withAll act operands $ \values ->
        case applyValuePrim asInt asString asArray op values of
          Just answer ->
            MMore (MExec rest (pushLocal (answerWith (MLit . LInt) MArray MVariant (MLit LUnit) answer) act) k)
          Nothing -> MStuck (show op <> " cannot take " <> show (length values) <> " operands")
  BPrim op operands _ rest -> withAll act operands $ \values ->
    case traverse compared values of
      Left other -> MStuck ("cannot use " <> show other <> " as an operand")
      Right ready -> case applyPrim op ready of
        Just answer -> MMore (MExec rest (pushLocal (MLit answer) act) k)
        Nothing ->
          MStuck (show op <> " cannot take " <> show (length ready) <> " operands")
  BClosure blockId captures _ rest -> withAll act captures $ \values ->
    MMore (MExec rest (pushLocal (MClosure blockId (Seq.fromList values)) act) k)
  BRecord fields _ rest -> withAll act (map snd fields) $ \values ->
    MMore (MExec rest (pushLocal (MRecord (zip (map fst fields) values)) act) k)
  BField record name _ rest -> with act record $ \value -> case value of
    MRecord fields
      | Just found <- lookup name fields ->
          MMore (MExec rest (pushLocal found act) k)
    other -> MStuck ("cannot read a field of " <> show other)
  BVariant name payload _ rest -> with act payload $ \value ->
    MMore (MExec rest (pushLocal (MVariant name value) act) k)
  BMatch subject arms -> with act subject $ \value -> case value of
    MVariant name payload
      | Just (_, _, chosen) <- find (\(label, _, _) -> label == name) arms ->
          MMore (MExec chosen (pushLocal payload act) k)
    other -> MStuck ("cannot match on " <> show other)
  BIf condition this that -> with act condition $ \value -> case value of
    MLit (LBool True) -> MMore (MExec this act k)
    MLit (LBool False) -> MMore (MExec that act k)
    other -> MStuck ("cannot use " <> show other <> " as a bool")
  BReturn operand -> with act operand (\value -> MMore (MRet value k))
  BTail fn arg -> with act fn $ \fnValue ->
    with act arg $ \argValue -> applyValue program fnValue argValue k
  -- The block reads the closure's environment, and the closure is its self.
  BCall blockId fn args -> with act fn $ \fnValue -> withAll act args $ \values ->
    case (fnValue, values) of
      (MClosure _ env, first : rest) ->
        enter program blockId (MActivation first (Just fnValue) Nothing env mempty (Seq.fromList rest) Nothing) k
      _ -> MStuck ("cannot call " <> show fnValue <> " with every argument")
  BPerform effect operation arg -> with act arg $ \value ->
    case splitAtHandler effect operation k of
      Nothing -> MBlocked effect operation value k
      -- In place, the clause answers to the whole continuation.
      Just (captured, blockId, env, rest)
        | operation `elem` inPlace captured ->
            enter program blockId (MActivation value (stateOf captured) Nothing env mempty mempty Nothing) k
        | otherwise ->
            enter program blockId (clauseActivation value captured env) rest
    where
      -- The captured part ends with the mark that serves the operation.
      inPlace captured = case reverse captured of
        MFMark handler : _ -> rhInPlace handler
        _ -> []
  BPush blockId captures rest -> withAll act captures $ \values ->
    MMore (MExec rest act (MFReturn blockId (Seq.fromList values) : k))
  -- The machine always takes the heap road. The Wasm one is the same
  -- computation with the frame left on the Wasm stack.
  BPureCall blockId fn args _ (frame, captures) _ -> withAll act captures $ \values ->
    machineStep program (MExec (BCall blockId fn args) act (MFReturn frame (Seq.fromList values) : k))
  -- The machine does not write the rest twice. A jump enters the frame
  -- block with the same value and the same captures a frame would have had.
  BJoin _ bound (frame, captures) _ -> withAll act captures $ \values ->
    MMore (MExec bound act {acJoin = Just (frame, Seq.fromList values)} k)
  BJump value -> with act value $ \answer -> case acJoin act of
    Just (frame, env) -> enter program frame (MActivation answer Nothing Nothing env mempty mempty Nothing) k
    Nothing -> MStuck "a jump with no join to go to"
  BHold effect value next -> with act value $ \answer -> with act next $ \held ->
    MMore (MRet answer (rehold effect held k))
  BMark handler rest -> case runtimeHandler act handler of
    Left message -> MStuck message
    Right runtime -> MMore (MExec rest act (MFMark runtime : k))
machineStep _ (MRet value []) = MDone value
machineStep program (MRet value (MFReturn blockId env : k)) =
  enter program blockId (MActivation value Nothing Nothing env mempty mempty Nothing) k
-- The body finished without performing, so the mark pops and the return
-- block runs. Core made that block total, so there is always one.
machineStep program (MRet value (MFMark handler : k)) =
  let (blockId, env) = rhReturn handler
   in enter program blockId (MActivation value (rhState handler) Nothing env mempty mempty Nothing) k

enter :: MachineProgram -> BlockId -> MActivation -> MKont -> MStep
enter program blockId act k = case M.lookup blockId (mpBlocks program) of
  Nothing -> MStuck ("no block " <> show blockId)
  Just block -> MMore (MExec (bBody block) act k)

applyValue :: MachineProgram -> MValue -> MValue -> MKont -> MStep
applyValue program fnValue argValue k = case fnValue of
  MClosure blockId env ->
    enter program blockId (MActivation argValue (Just fnValue) Nothing env mempty mempty Nothing) k
  -- A handler that holds a value resumes with the next one too, so the
  -- first argument waits for the second.
  MCont captured
    | Just _ <- stateOf captured -> MMore (MRet (MResume captured argValue) k)
    | otherwise -> MMore (MRet argValue (captured <> k))
  MResume captured value -> MMore (MRet value (holding argValue captured <> k))
  other -> MStuck ("cannot apply " <> show other <> ", it is not a function")

-- | A clause and a return clause are no closure, so what they would read as
-- themselves is free. What the handler holds goes there, as 'OState'.
clauseActivation :: MValue -> MKont -> Seq MValue -> MActivation
clauseActivation value captured env =
  MActivation value (stateOf captured) (Just (MCont captured)) env mempty mempty Nothing

-- | What the mark a captured continuation ends at holds.
stateOf :: MKont -> Maybe MValue
stateOf captured = case reverse captured of
  MFMark handler : _ -> rhState handler
  _ -> Nothing

-- | The continuation with the first handler for an effect holding a new
-- value. The machine changes nothing in place; Wasm does, when it can.
rehold :: Effect -> MValue -> MKont -> MKont
rehold effect held = go
  where
    go (MFMark handler : rest)
      | rhEffect handler == effect = MFMark handler {rhState = Just held} : rest
    go (frame : rest) = frame : go rest
    go [] = []

-- | The captured continuation with its mark holding the next value. The old
-- one is left as it was, so resuming it again starts from there.
holding :: MValue -> MKont -> MKont
holding next captured = case reverse captured of
  MFMark handler : above -> reverse (MFMark handler {rhState = Just next} : above)
  _ -> captured

-------------------------------------------------------------------------------
-- operands
-------------------------------------------------------------------------------

with :: MActivation -> Operand -> (MValue -> MStep) -> MStep
with act operand use = either MStuck use (resolve act operand)

withAll :: MActivation -> [Operand] -> ([MValue] -> MStep) -> MStep
withAll act operands use = either MStuck use (traverse (resolve act) operands)

resolve :: MActivation -> Operand -> Either String MValue
resolve act = \case
  OLit lit -> Right (MLit lit)
  OParam -> Right (acParam act)
  OCont -> note "cont read outside a handler clause" (acCont act)
  OSelf -> note "self read outside a closure" (acSelf act)
  -- A member of a recursive group, over the environment every member of the
  -- group shares. That is the one this block is running with.
  OCode blockId -> Right (MClosure blockId (acEnv act))
  OEnv index -> at "env" index (acEnv act)
  OLocal index -> at "local" index (acLocals act)
  OArg index -> at "argument" index (acArgs act)
  -- See 'clauseActivation'.
  OState -> note "state read outside a handler that holds one" (acSelf act)
  where
    note message = maybe (Left message) Right
    at what index values = case Seq.lookup index values of
      Just value -> Right value
      Nothing -> Left (what <> " " <> show index <> " is out of range")

pushLocal :: MValue -> MActivation -> MActivation
pushLocal value act = act {acLocals = acLocals act |> value}

runtimeHandler :: MActivation -> MHandler -> Either String MRuntimeHandler
runtimeHandler act handler = do
  rhReturn <- target (mhReturn handler)
  rhClauses <- traverse clause (mhClauses handler)
  rhState <- traverse (resolve act) (mhState handler)
  pure
    MRuntimeHandler
      { rhEffect = mhEffect handler,
        rhReturn,
        rhClauses,
        rhInPlace = mhInPlace handler,
        rhState
      }
  where
    target (blockId, captures) =
      (,) blockId . Seq.fromList <$> traverse (resolve act) captures
    clause (operation, blockId, captures) = do
      (_, env) <- target (blockId, captures)
      pure (operation, blockId, env)

-------------------------------------------------------------------------------
-- handlers
-------------------------------------------------------------------------------

-- | The same search the other two machines do. The captured continuation
-- keeps the mark, so a resume reinstalls the handler.
splitAtHandler ::
  Effect -> Operation -> MKont -> Maybe (MKont, BlockId, Seq MValue, MKont)
splitAtHandler effect operation = go []
  where
    go _ [] = Nothing
    go acc (MFMark handler : rest)
      | rhEffect handler == effect,
        Just (_, blockId, env) <- findClause handler =
          Just (reverse (MFMark handler : acc), blockId, env, rest)
      where
        findClause = find (\(op, _, _) -> op == operation) . rhClauses
    go acc (frame : rest) = go (frame : acc) rest

-- | How an array operator sees an int and an array.
asInt :: MValue -> Maybe Int
asInt = \case
  MLit (LInt n) -> Just n
  _ -> Nothing

asString :: MValue -> Maybe Text
asString = \case
  MLit (LString text) -> Just text
  _ -> Nothing

asArray :: MValue -> Maybe (Seq MValue)
asArray = \case
  MArray values -> Just values
  _ -> Nothing
