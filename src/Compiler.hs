-- | The CEK machine. The syntax it runs on lives in "Compiler.Types".
module Compiler
  ( step,
    steps,
    stepsPrintWriter,
    compared,
    renderValue,
    Value (..),
    Env (..),
    Frame (..),
    Kont,
    State (..),
    Step (..),
    EvalError (..),
  )
where

import Compiler.Types
import Data.Foldable (toList)
import Data.List (find, intercalate)
import Data.Map qualified as M
import Data.Sequence (Seq)
import Data.Text qualified as T

-------------------------------------------------------------------------------
-- machine
-------------------------------------------------------------------------------

-- return value from evaluation
data Value a
  = VLit Lit
  | VClosure (Env a) [Identifier] (Expr a)
  | -- | A function that can call itself. It carries its own name, so applying
    -- it binds every name of its group, this one included, to a value like
    -- this one. Nothing is mutated, which is what keeps a multi-shot resume
    -- sound and what lets a group be mutual with no cycle in the data.
    --
    -- The int says which binding of the group this value is.
    VRecClosure (Env a) [RecBinding (Expr a)] Int
  | VRecord [(Label, Value a)]
  | VVariant Label (Value a)
  | VArray (Seq (Value a))
  | VCont (Kont a)
  deriving (Eq, Ord)

instance Show (Value a) where
  show (VLit l) = show l
  show (VClosure _ _ _) = "VClosure"
  show VRecClosure {} = "VRecClosure"
  show (VVariant (Label name) payload) = T.unpack name <> " " <> show payload
  show (VRecord fields) =
    "{" <> intercalate ", " [T.unpack name <> ": " <> show v | (Label name, v) <- fields] <> "}"
  show (VArray values) = "[" <> intercalate ", " (map show (toList values)) <> "]"
  show (VCont _) = "VCont"

newtype Env a = Env (M.Map Identifier (Value a))
  deriving newtype (Eq, Ord, Show)

data Frame a
  = -- | The function of a call is evaluating, and these are its arguments.
    FCallee (Env a) [Expr a]
  | -- | One argument of a call is evaluating. Hold the function, the
    -- arguments already done, in reverse, and the ones still to run.
    FArgs (Value a) [Value a] (Env a) [Expr a]
  | FLet Identifier (Env a) (Expr a)
  | -- | Where the perform is written, so a host can say where an answer
    -- came from.
    FPerform a Effect Operation
  | -- | A handler, its environment, and the value it holds now if it holds
    -- one.
    FMark (Handler (Expr a)) (Env a) (Maybe (Value a))
  | -- | The first value of a handler that holds one is evaluating. The body
    -- runs once it is known.
    FState (Handler (Expr a)) (Env a) (Expr a)
  | -- | One operand is evaluating. Hold the operands already done, in
    -- reverse, and the ones still to run. The same shape 'FRecord' has.
    FPrim PrimOp [Value a] (Env a) [Expr a]
  | FIf (Env a) (Expr a) (Expr a)
  | -- | Fields already done, the label being worked on, and what is left.
    FRecord [(Label, Value a)] Label (Env a) [(Label, Expr a)]
  | FField Label
  | FVariant Label
  | FMatch (Env a) [Arm (Expr a)]
  deriving (Eq, Ord, Show)

type Kont a = [Frame a]

data State a
  = Eval (Expr a) (Env a) (Kont a)
  | Apply (Value a) (Kont a)
  deriving (Eq, Ord, Show)

data Step a
  = More (State a)
  | Done (Value a)
  | -- | No handler serves this perform, so the host has to. Where it is
    -- written comes first.
    Blocked a Effect Operation (Value a) (Kont a)
  | Stuck (EvalError a)
  deriving (Eq, Ord, Show)

steps :: State a -> Step a
steps state =
  case step state of
    More nextState -> steps nextState
    other -> other

-- | 'steps' with a host handler for @print@ bolted on.
--
-- The printed lines come back in the order they were printed.
stepsPrintWriter :: State a -> ([String], Step a)
stepsPrintWriter state =
  let (writer, result) = go [] state in (reverse writer, result)
  where
    go writer state' =
      case steps state' of
        -- if we encounter IO printing, add it to our "writer" and continue
        Blocked _ _ operation v frames
          | isHostDiscard operation ->
              go writer (Apply (VLit LUnit) frames)
          | Just answer <- hostReads operation ->
              go writer (Apply (VLit answer) frames)
          | isHostPrint operation ->
              go (printed v : writer) (Apply (VLit LUnit) frames)
        other -> (writer, other)

-- | A value the way a recorded answer writes it.
renderValue :: Value a -> String
renderValue (VLit lit) = show lit
renderValue VClosure {} = "<function>"
renderValue VRecClosure {} = "<function>"
renderValue (VVariant (Label name) payload) = T.unpack (baseName name) <> " " <> renderValue payload
renderValue (VRecord fields) =
  "{" <> intercalate ", " [T.unpack name <> ": " <> renderValue v | (Label name, v) <- fields] <> "}"
renderValue (VArray values) = "[" <> intercalate ", " (map renderValue (toList values)) <> "]"
renderValue (VCont _) = "<continuation>"

-- | What @==@ compares a value as. A closure and a continuation have no
-- compared form, which is what the typechecker already said about them, so
-- the value comes back to say what went wrong.
compared :: Value a -> Either (Value a) Compared
compared (VLit lit) = Right (ComparedLit lit)
compared (VRecord fields) =
  ComparedRecord <$> traverse (\(label, held) -> (,) label <$> compared held) fields
compared (VVariant label payload) = ComparedVariant label <$> compared payload
compared (VArray values) = ComparedArray <$> traverse compared (toList values)
compared other = Left other

-- | A host writes the text of a string, not the way it is written in source.
printed :: Value a -> String
printed (VLit lit) = printedForm lit
printed other = show other

step :: State a -> Step a
step (Apply val []) = Done val
step (Eval (Expr _ (Spread {})) _ _) = Stuck UnexpandedSpread
step (Eval (Expr _ (Lit l)) _ k) = More (Apply (VLit l) k)
step (Eval (Expr _ (Var v)) (Env env) k) =
  case M.lookup v env of
    Just val -> More (Apply val k)
    Nothing -> Stuck (VarNotFound v)
step (Eval (Expr _ (Handle expr handler)) env k) = case hState handler of
  Nothing -> More (Eval expr env (FMark handler env Nothing : k))
  Just (_, initial) -> More (Eval initial env (FState handler env expr : k))
step (Apply held (FState handler env expr : k)) =
  More (Eval expr env (FMark handler env (Just held) : k))
-- The body finished without performing, so the mark pops. A return clause
-- runs in the handler's own environment. No return clause means the implicit
-- @return x -> x@, so the value passes straight through.
step (Apply val (FMark handler henv held : k)) =
  case hReturn handler of
    Nothing -> More (Apply val k)
    Just (identifier, body) ->
      More (Eval body (envWithBinding identifier val (withHeld handler held henv)) k)
step (Eval (Expr ann (Perform effect operation arg)) env k) =
  More (Eval arg env (FPerform ann effect operation : k))
step (Apply val (FPerform ann effect operation : k)) =
  case splitAtHandler effect operation k of
    Nothing -> Blocked ann effect operation val k
    Just (captured, clause, henv, rest) ->
      let env =
            envWithBinding
              (cParam clause)
              val
              (envWithBinding (cContinuation clause) (VCont captured) (withHeld' captured henv))
       in More (Eval (cBody clause) env rest)
step (Eval (Expr _ (Lambda params body)) env k) =
  More (Apply (VClosure env (map fst params) body) k)
-- The function first, then each argument, left to right.
step (Eval (Expr _ (App fn args)) env k) =
  More (Eval fn env (FCallee env args : k))
step (Apply fnVal (FCallee env args : k)) = case args of
  (first : rest) -> More (Eval first env (FArgs fnVal [] env rest : k))
  [] -> callValue fnVal [] k
step (Apply argVal (FArgs fnVal done env rest : k)) = case rest of
  (next : more) -> More (Eval next env (FArgs fnVal (argVal : done) env more : k))
  [] -> callValue fnVal (reverse (argVal : done)) k
step (Eval (Expr _ (Let identifier _ bound body)) env k) =
  More (Eval bound env (FLet identifier env body : k))
step (Apply val (FLet identifier env body : k)) =
  More (Eval body (envWithBinding identifier val env) k)
-- Making the closures performs nothing, so there is no frame and no step.
step (Eval (Expr _ (LetRec group letBody)) env k) =
  More (Eval letBody (bindGroup env group) k)
-- Left to right, the same order an application uses. An operator with no
-- operands, which only @[]@ is, runs at once.
step (Eval (Expr _ (Prim op operands)) env k) = case operands of
  (first : rest) -> More (Eval first env (FPrim op [] env rest : k))
  [] -> runPrim op [] k
step (Apply value (FPrim op done env rest : k)) = case rest of
  (next : more) -> More (Eval next env (FPrim op (value : done) env more : k))
  [] -> runPrim op (reverse (value : done)) k
-- A record runs its fields left to right, as written.
step (Eval (Expr _ (Record fields)) env k) = case fields of
  [] -> More (Apply (VRecord []) k)
  ((name, expr) : rest) -> More (Eval expr env (FRecord [] name env rest : k))
step (Apply val (FRecord done name env rest : k)) =
  case rest of
    [] -> More (Apply (VRecord (sortFields ((name, val) : done))) k)
    ((next, expr) : more) ->
      More (Eval expr env (FRecord ((name, val) : done) next env more : k))
step (Eval (Expr _ (Field record name)) env k) =
  More (Eval record env (FField name : k))
step (Apply val (FField name : k)) = case val of
  VRecord fields | Just found <- lookup name fields -> More (Apply found k)
  other -> Stuck (ExpectedRecordValue other)
step (Eval (Expr _ (Variant name payload)) env k) =
  More (Eval payload env (FVariant name : k))
step (Apply val (FVariant name : k)) = More (Apply (VVariant name val) k)
step (Eval (Expr _ (Match subject arms)) env k) =
  More (Eval subject env (FMatch env arms : k))
step (Apply val (FMatch env arms : k)) = case val of
  VVariant name payload
    | Just arm <- find ((== name) . armCase) arms ->
        More (Eval (armBody arm) (envWithBinding (armBind arm) payload env) k)
  other -> Stuck (ExpectedVariantValue other)
step (Eval (Expr _ (If condition this that)) env k) =
  More (Eval condition env (FIf env this that : k))
step (Apply val (FIf env this that : k)) =
  case val of
    VLit (LBool True) -> More (Eval this env k)
    VLit (LBool False) -> More (Eval that env k)
    other -> Stuck (ExpectedBoolValue other)

-- | Call a function with every argument it takes.
callValue :: Value a -> [Value a] -> Kont a -> Step a
callValue fnVal args k = case fnVal of
  VClosure cenv params body
    | length params == length args ->
        More (Eval body (bindAll (zip params args) cenv) k)
  -- The group is bound first, so a parameter of the same name shadows it.
  VRecClosure cenv group index
    | Just b <- lookupAt index group,
      length (rbParams b) == length args ->
        More (Eval (rbBody b) (bindAll (zip (rbParams b) args) (bindGroup cenv group)) k)
  -- A handler that holds a value resumes with the next one as well.
  VCont captured
    | holdsValue captured, [val, next] <- args -> More (Apply val (holding next captured <> k))
    | not (holdsValue captured), [val] <- args -> More (Apply val (captured <> k))
  other -> Stuck (ExpectedFunctionValue other)
  where
    bindAll pairs env = foldl (\acc (name, val) -> envWithBinding name val acc) env pairs

-- | Run an operator on its operands, all of them values now.
runPrim :: PrimOp -> [Value a] -> Kont a -> Step a
runPrim op operands k
  | isValuePrim op = case applyValuePrim asInt asString asArray op operands of
      Just answer -> More (Apply (answerWith VLit VArray VVariant (VLit LUnit) answer) k)
      Nothing -> Stuck (ExpectedIntValue (VLit LUnit))
  | otherwise = case traverse compared operands of
      Left other -> Stuck (ExpectedIntValue other)
      Right ready
        | Just answer <- applyPrim op ready -> More (Apply (VLit answer) k)
        | otherwise -> Stuck (ExpectedIntValue (VLit LUnit))
  where
    asInt = \case
      VLit (LInt n) -> Just n
      _ -> Nothing
    asString = \case
      VLit (LString text) -> Just text
      _ -> Nothing
    asArray = \case
      VArray values -> Just values
      _ -> Nothing

-- | The name a handler holds its value under, bound to that value.
withHeld :: Handler e -> Maybe (Value a) -> Env a -> Env a
withHeld handler held env = case (hState handler, held) of
  (Just (name, _), Just value) -> envWithBinding name value env
  _ -> env

-- | The same, for the mark that ends a captured continuation.
withHeld' :: Kont a -> Env a -> Env a
withHeld' captured env = case reverse captured of
  FMark handler _ held : _ -> withHeld handler held env
  _ -> env

-- | Whether a captured continuation ends at a handler that holds a value.
holdsValue :: Kont a -> Bool
holdsValue captured = case reverse captured of
  FMark _ _ (Just _) : _ -> True
  _ -> False

-- | The captured continuation, with its handler holding the next value.
-- Nothing is changed in place: the old continuation still holds the old one,
-- so resuming it again starts from where it was.
holding :: Value a -> Kont a -> Kont a
holding next captured = case reverse captured of
  FMark handler henv (Just _) : above -> reverse (FMark handler henv (Just next) : above)
  _ -> captured

envWithBinding :: Identifier -> Value a -> Env a -> Env a
envWithBinding identifier val (Env env) =
  Env $ M.insert identifier val env

-- | Bind every name of a recursive group, each to a closure over the same
-- environment. No value holds another, so there is no cycle to tie.
bindGroup :: Env a -> [RecBinding (Expr a)] -> Env a
bindGroup env group =
  foldr
    (\(index, b) -> envWithBinding (rbName b) (VRecClosure env group index))
    env
    (zip [0 ..] group)

-- | The binding at a position of a group. The position came from the group
-- it names, so this always finds one.
lookupAt :: Int -> [b] -> Maybe b
lookupAt index xs = case drop index xs of
  (found : _) -> Just found
  [] -> Nothing

-- | Find the innermost handler for the effect that has a clause for the
-- operation, then split the continuation at it.
--
-- The captured continuation keeps the FMark, so a resume reinstalls the
-- handler. These are deep handlers. Drop the FMark and they become shallow,
-- and then a handler serves one perform only.
--
-- A handler for the right effect with no clause for the operation is skipped.
-- The parser rejects such a handler, so this case should not arise.
splitAtHandler ::
  Effect -> Operation -> Kont a -> Maybe (Kont a, Clause (Expr a), Env a, Kont a)
splitAtHandler effect operation = go []
  where
    go _ [] = Nothing
    go acc (FMark h henv held : rest)
      | hEffect h == effect,
        Just clause <- findClause operation h =
          Just (reverse (FMark h henv held : acc), clause, henv, rest)
    go acc (f : rest) = go (f : acc) rest

findClause :: Operation -> Handler e -> Maybe (Clause e)
findClause operation handler =
  find ((== operation) . cOperation) (hClauses handler)

-- | The typechecker rules all of these out. The machine still has to be
-- total, so they stay.
data EvalError a
  = VarNotFound Identifier
  | ExpectedFunctionValue (Value a)
  | ExpectedIntValue (Value a)
  | ExpectedBoolValue (Value a)
  | ExpectedRecordValue (Value a)
  | ExpectedVariantValue (Value a)
  | -- | The typechecker turns every spread into the record it builds, so
    -- the machine never meets one.
    UnexpandedSpread
  deriving (Eq, Ord, Show)
