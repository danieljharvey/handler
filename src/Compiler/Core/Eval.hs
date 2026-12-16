-- | A CEK machine for Core.
--
-- This exists to check the lowering. It must agree with "Compiler" on every
-- program, and @Compiler.steps@ stays the reference forever.
--
-- Core is in A-normal form, so this machine needs two frames where the
-- surface one needs more. @FCallee@ and @FArgs@ hold a half-evaluated call
-- and @FPerform@ holds an effect while its argument runs. With atomic
-- operands there is nothing to hold.
module Compiler.Core.Eval
  ( CoreValue (..),
    CoreEnv (..),
    CoreFrame (..),
    CoreKont,
    CoreState (..),
    CoreStep (..),
    coreSteps,
    coreStepsPrintWriter,
  )
where

import Compiler.Core.Types
import Compiler.Types
import Data.Foldable (toList)
import Data.List (find, intercalate)
import Data.Map qualified as M
import Data.Sequence (Seq)
import Data.Text qualified as T

data CoreValue a
  = CVLit Lit
  | CVClosure (CoreEnv a) [Name] (Core a)
  | -- | Carries its whole group, so applying it can bind every name of the
    -- group. The int says which binding of the group this value is.
    CVRecClosure (CoreEnv a) [(Name, [Name], Core a)] Int
  | CVRecord [(Label, CoreValue a)]
  | CVVariant Label (CoreValue a)
  | CVArray (Seq (CoreValue a))
  | CVCont (CoreKont a)
  deriving (Eq, Ord)

instance Show (CoreValue a) where
  show (CVLit lit) = show lit
  show CVClosure {} = "CVClosure"
  show CVRecClosure {} = "CVRecClosure"
  show (CVVariant (Label name) payload) = T.unpack name <> " " <> show payload
  show (CVRecord fields) =
    "{" <> intercalate ", " [T.unpack name <> ": " <> show v | (Label name, v) <- fields] <> "}"
  show (CVArray values) = "[" <> intercalate ", " (map show (toList values)) <> "]"
  show (CVCont _) = "CVCont"

newtype CoreEnv a = CoreEnv (M.Map Name (CoreValue a))
  deriving newtype (Eq, Ord, Show)

-- | The two frames that survive A-normal form.
data CoreFrame a
  = CFLet Name (CoreEnv a) (Core a)
  | -- | A handler, its environment, and what it holds now if it holds
    -- anything.
    CFMark (CoreHandler (Core a)) (CoreEnv a) (Maybe (CoreValue a))
  deriving (Eq, Ord, Show)

type CoreKont a = [CoreFrame a]

data CoreState a
  = CoreEval (Core a) (CoreEnv a) (CoreKont a)
  | CoreApply (CoreValue a) (CoreKont a)
  deriving (Eq, Ord, Show)

data CoreStep a
  = CoreMore (CoreState a)
  | CoreDone (CoreValue a)
  | CoreBlocked Effect Operation (CoreValue a) (CoreKont a)
  | CoreStuck String
  deriving (Eq, Ord, Show)

coreSteps :: CoreState a -> CoreStep a
coreSteps state = case coreStep state of
  CoreMore next -> coreSteps next
  other -> other

-- | 'coreSteps' with the same host handler for @print@ that "Compiler" uses.
-- The printed lines come back in the order they were printed.
coreStepsPrintWriter :: CoreState a -> ([String], CoreStep a)
coreStepsPrintWriter state =
  let (writer, result) = go [] state in (reverse writer, result)
  where
    go writer state' = case coreSteps state' of
      CoreBlocked _ operation value frames
        | isHostDiscard operation ->
            go writer (CoreApply (CVLit LUnit) frames)
        | Just answer <- hostReads operation ->
            go writer (CoreApply (CVLit answer) frames)
        | isHostPrint operation ->
            go (printed value : writer) (CoreApply (CVLit LUnit) frames)
      other -> (writer, other)

-------------------------------------------------------------------------------
-- one step
-------------------------------------------------------------------------------

-- | A host writes the text of a string, not the way it is written in source.
printed :: CoreValue a -> String
printed (CVLit lit) = printedForm lit
printed other = show other

coreStep :: CoreState a -> CoreStep a
coreStep (CoreApply value []) = CoreDone value
coreStep (CoreEval (Core _ body) env k) = case body of
  CAtom atom -> withAtom env atom (\value -> CoreMore (CoreApply value k))
  CLam names lambdaBody -> CoreMore (CoreApply (CVClosure env names lambdaBody) k)
  CLet name bound letBody -> CoreMore (CoreEval bound env (CFLet name env letBody : k))
  -- Making the closures performs nothing, so there is no frame and no step.
  CLetRec group letBody -> CoreMore (CoreEval letBody (bindGroup env group) k)
  -- Every operand is an atom, so a call needs no frame at all.
  CApp fn args ->
    withAtom env fn $ \fnValue ->
      withAtoms env args $ \values ->
        applyValue fnValue values k
  CCall fn args -> withAtom env (AVar fn) $ \fnValue ->
    withAtoms env args $ \values -> applyValue fnValue values k
  CPrim op atoms -> primStep env op atoms k
  -- Every field is an atom, so a record is built in one step.
  CRecord fields -> withAtoms env (map snd fields) $ \values ->
    CoreMore (CoreApply (CVRecord (zip (map fst fields) values)) k)
  CVariant name payload -> withAtom env payload $ \value ->
    CoreMore (CoreApply (CVVariant name value) k)
  CMatch subject arms -> withAtom env subject $ \value -> case value of
    CVVariant name payload
      | Just (_, bound, chosen) <- find (\(c, _, _) -> c == name) arms ->
          CoreMore (CoreEval chosen (bind bound payload env) k)
    other -> CoreStuck ("cannot match on " <> show other)
  CField record name -> withAtom env record $ \value -> case value of
    CVRecord fields
      | Just found <- lookup name fields -> CoreMore (CoreApply found k)
    other -> CoreStuck ("cannot read a field of " <> show other)
  CIf condition this that ->
    withAtom env condition $ \value -> case value of
      CVLit (LBool True) -> CoreMore (CoreEval this env k)
      CVLit (LBool False) -> CoreMore (CoreEval that env k)
      other -> CoreStuck ("cannot use " <> show other <> " as a bool")
  -- The argument is an atom, so the handler search happens right here.
  CPerform effect operation arg ->
    withAtom env arg $ \value -> case splitAtHandler effect operation k of
      Nothing -> CoreBlocked effect operation value k
      -- A clause that runs in place answers to the perform's continuation,
      -- all of it, so nothing is split off.
      Just (captured, clause, henv, _)
        | ccInPlace clause ->
            CoreMore (CoreEval (ccBody clause) (bind (ccParam clause) value (heldIn captured henv)) k)
      Just (captured, clause, henv, rest) ->
        let bound =
              bind (ccParam clause) value $
                bind (ccContinuation clause) (CVCont captured) (heldIn captured henv)
         in CoreMore (CoreEval (ccBody clause) bound rest)
  -- The clause ran in place, so the handler it belongs to is the first one
  -- for its effect on the way out. It holds the next value from here on.
  CAnswerHolding effect value next ->
    withAtom env value $ \answer -> withAtom env next $ \held ->
      CoreMore (CoreApply answer (rehold effect held k))
  CHandle handleBody handler -> case chState handler of
    Nothing -> CoreMore (CoreEval handleBody env (CFMark handler env Nothing : k))
    Just (_, initial) -> withAtom env initial $ \held ->
      CoreMore (CoreEval handleBody env (CFMark handler env (Just held) : k))
-- The body finished without performing, so the mark pops. The return clause
-- is always there in Core, and it runs in the handler's own environment.
coreStep (CoreApply value (CFMark handler henv held : k)) =
  let (name, returnBody) = chReturn handler
   in CoreMore (CoreEval returnBody (bind name value (holdingIn handler held henv)) k)
coreStep (CoreApply value (CFLet name env letBody : k)) =
  CoreMore (CoreEval letBody (bind name value env) k)

-- | Look an atom up. A literal is itself; a variable must be bound, because
-- lowering gave every binder a unique name.
withAtom :: CoreEnv a -> Atom -> (CoreValue a -> CoreStep a) -> CoreStep a
withAtom _ (ALit lit) use = use (CVLit lit)
withAtom (CoreEnv env) (AVar name) use = case M.lookup name env of
  Just value -> use value
  Nothing -> CoreStuck ("the name " <> show name <> " is not bound")

-- | Look several atoms up, keeping the order.
withAtoms ::
  CoreEnv a -> [Atom] -> ([CoreValue a] -> CoreStep a) -> CoreStep a
withAtoms _ [] use = use []
withAtoms env (atom : rest) use =
  withAtom env atom (\value -> withAtoms env rest (use . (value :)))

-- | Call a function with every argument it takes.
applyValue :: CoreValue a -> [CoreValue a] -> CoreKont a -> CoreStep a
applyValue fnValue values k = case fnValue of
  CVClosure cenv names body
    | length names == length values -> CoreMore (CoreEval body (bindAll names values cenv) k)
  -- The group is bound first, so a parameter of the same name shadows it.
  CVRecClosure cenv group index
    | ((_, params, body) : _) <- drop index group,
      length params == length values ->
        CoreMore (CoreEval body (bindAll params values (bindGroup cenv group)) k)
  -- A handler that holds a value resumes with the next one as well.
  CVCont captured
    | holdsValue captured, [value, next] <- values -> CoreMore (CoreApply value (holding next captured <> k))
    | not (holdsValue captured), [value] <- values -> CoreMore (CoreApply value (captured <> k))
  other -> CoreStuck ("cannot call " <> show other <> " with " <> show (length values) <> " arguments")
  where
    bindAll names vals env = foldl (\acc (name, value) -> bind name value acc) env (zip names vals)

primStep :: CoreEnv a -> PrimOp -> [Atom] -> CoreKont a -> CoreStep a
primStep env op atoms k =
  withAtoms env atoms $ \values ->
    if isValuePrim op
      then arrayStep values
      else case traverse compared values of
        Left other -> CoreStuck (wrongOperand other)
        Right operands -> case applyPrim op operands of
          Just answer -> CoreMore (CoreApply (CVLit answer) k)
          Nothing ->
            CoreStuck (show op <> " cannot take " <> show (length operands) <> " operands")
  where
    compared (CVLit lit) = Right (ComparedLit lit)
    compared (CVRecord fields) =
      ComparedRecord <$> traverse (\(label, held) -> (,) label <$> compared held) fields
    compared (CVVariant label payload) = ComparedVariant label <$> compared payload
    compared (CVArray values) = ComparedArray <$> traverse compared (toList values)
    compared other = Left other
    arrayStep values = case applyValuePrim asInt asString asArray op values of
      Just answer -> CoreMore (CoreApply (answerWith CVLit CVArray CVVariant (CVLit LUnit) answer) k)
      Nothing -> CoreStuck (show op <> " cannot take " <> show (length values) <> " operands")
    asInt = \case
      CVLit (LInt n) -> Just n
      _ -> Nothing
    asString = \case
      CVLit (LString text) -> Just text
      _ -> Nothing
    asArray = \case
      CVArray values -> Just values
      _ -> Nothing

wrongOperand :: CoreValue a -> String
wrongOperand value = "cannot use " <> show value <> " as an operand"

-- | The continuation with the first handler for an effect holding a new
-- value. Nothing is changed in place: the frames above it are copied.
rehold :: Effect -> CoreValue a -> CoreKont a -> CoreKont a
rehold effect held = go
  where
    go (CFMark handler henv (Just _) : rest)
      | chEffect handler == effect = CFMark handler henv (Just held) : rest
    go (frame : rest) = frame : go rest
    go [] = []

-- | The name a handler holds its value under, bound to that value.
holdingIn :: CoreHandler e -> Maybe (CoreValue a) -> CoreEnv a -> CoreEnv a
holdingIn handler held env = case (chState handler, held) of
  (Just (name, _), Just value) -> bind name value env
  _ -> env

-- | The same, for the mark a captured continuation ends at.
heldIn :: CoreKont a -> CoreEnv a -> CoreEnv a
heldIn captured env = case reverse captured of
  CFMark handler _ held : _ -> holdingIn handler held env
  _ -> env

holdsValue :: CoreKont a -> Bool
holdsValue captured = case reverse captured of
  CFMark _ _ (Just _) : _ -> True
  _ -> False

-- | The captured continuation with its handler holding the next value. The
-- old one is left as it was, so resuming it again starts from there.
holding :: CoreValue a -> CoreKont a -> CoreKont a
holding next captured = case reverse captured of
  CFMark handler henv (Just _) : above -> reverse (CFMark handler henv (Just next) : above)
  _ -> captured

bind :: Name -> CoreValue a -> CoreEnv a -> CoreEnv a
bind name value (CoreEnv env) = CoreEnv (M.insert name value env)

-- | Bind every name of a recursive group, each to a closure over the same
-- environment. No value holds another, so there is no cycle to tie.
bindGroup :: CoreEnv a -> [(Name, [Name], Core a)] -> CoreEnv a
bindGroup env group =
  foldr
    (\(index, (name, _, _)) -> bind name (CVRecClosure env group index))
    env
    (zip [0 ..] group)

-- | The same search "Compiler" does. The captured continuation keeps the
-- mark, so a resume reinstalls the handler.
splitAtHandler ::
  Effect ->
  Operation ->
  CoreKont a ->
  Maybe (CoreKont a, CoreClause (Core a), CoreEnv a, CoreKont a)
splitAtHandler effect operation = go []
  where
    go _ [] = Nothing
    go acc (CFMark handler henv held : rest)
      | chEffect handler == effect,
        Just clause <- find ((== operation) . ccOperation) (chClauses handler) =
          Just (reverse (CFMark handler henv held : acc), clause, henv, rest)
    go acc (frame : rest) = go (frame : acc) rest
