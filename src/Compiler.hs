module Compiler
  ( steps,
    stepsPrintWriter,
    Value (..),
    Expr (..),
    Lit (..),
    Ty (..),
    Identifier (..),
    Effect (..),
    Operation (..),
    OpSig (..),
    EffectDecl (..),
    Program (..),
    Clause (..),
    Handler (..),
    State (..),
    Step (..),
    Env (..),
    EvalError (..),
  )
where

import Data.List (find)
import Data.Map qualified as M

data Expr
  = Var Identifier
  | Lit Lit
  | Lambda Identifier Expr
  | App Expr Expr
  | Let Identifier Expr Expr
  | -- | The effect label is resolved from the declarations, so the machine
    -- never needs a signature environment. The parser fills it in.
    Perform Effect Operation Expr
  | Handle Expr Handler
  deriving (Eq, Ord, Show)

-- return value from evaluation
data Value
  = VLit Lit
  | VClosure Env Identifier Expr
  | VCont Kont
  deriving (Eq, Ord)

instance Show Value where
  show (VLit l) = show l
  show (VClosure _ _ _) = "VClosure"
  show (VCont _) = "VCont"

newtype Env = Env (M.Map Identifier Value)
  deriving newtype (Eq, Ord, Show)

data Frame
  = FArg Env Expr
  | FFun Value
  | FLet Identifier Env Expr
  | FPerform Effect Operation
  | FMark Handler Env
  deriving (Eq, Ord, Show)

type Kont = [Frame]

data State
  = Eval Expr Env Kont
  | Apply Value Kont
  deriving (Eq, Ord, Show)

data Step
  = More State
  | Done Value
  | Blocked Effect Operation Value Kont
  | Stuck EvalError
  deriving (Eq, Ord, Show)

steps :: State -> Step
steps state =
  case step state of
    More nextState -> steps nextState
    other -> other

-- steps but we implement shitty "print"
stepsPrintWriter :: State -> ([String], Step)
stepsPrintWriter state =
  go [] state
  where
    go :: [String] -> State -> ([String], Step)
    go writer state' =
      case steps state' of
        -- if we encounter IO printing, add it to our "writer" and continue
        Blocked _ (Operation "print") v frames ->
          go (show v : writer) (Apply (VLit LUnit) frames)
        other -> (writer, other)

step :: State -> Step
step (Apply val []) = Done val
step (Eval (Lit l) _ k) = More (Apply (VLit l) k)
step (Eval (Var v) (Env env) k) =
  case M.lookup v env of
    Just val -> More (Apply val k)
    Nothing -> Stuck (VarNotFound v)
step (Eval (Handle expr handler) env k) =
  More (Eval expr env (FMark handler env : k))
-- The body finished without performing, so the mark pops. A return clause
-- runs in the handler's own environment. No return clause means the implicit
-- @return x -> x@, so the value passes straight through.
step (Apply val (FMark handler henv : k)) =
  case hReturn handler of
    Nothing -> More (Apply val k)
    Just (identifier, body) ->
      More (Eval body (envWithBinding identifier val henv) k)
step (Apply val (FFun (VCont captured) : k)) =
  More (Apply val (captured <> k))
step (Eval (Perform effect operation arg) env k) =
  More (Eval arg env (FPerform effect operation : k))
step (Apply val (FPerform effect operation : k)) =
  case splitAtHandler effect operation k of
    Nothing -> Blocked effect operation val k
    Just (captured, clause, henv, rest) ->
      let env =
            envWithBinding
              (cParam clause)
              val
              (envWithBinding (cContinuation clause) (VCont captured) henv)
       in More (Eval (cBody clause) env rest)
step (Eval (Lambda identifier body) env k) =
  More (Apply (VClosure env identifier body) k)
step (Eval (App fn arg) env k) =
  More (Eval fn env (FArg env arg : k))
step (Apply fnVal (FArg env arg : k)) =
  More (Eval arg env (FFun fnVal : k))
step (Apply argVal (FFun (VClosure cenv identifier body) : k)) =
  More (Eval body (envWithBinding identifier argVal cenv) k)
step (Apply _ (FFun other : _)) =
  Stuck (ExpectedFunctionValue other)
step (Eval (Let identifier bound body) env k) =
  More (Eval bound env (FLet identifier env body : k))
step (Apply val (FLet identifier env body : k)) =
  More (Eval body (envWithBinding identifier val env) k)

envWithBinding :: Identifier -> Value -> Env -> Env
envWithBinding identifier val (Env env) =
  Env $ M.insert identifier val env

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
  Effect -> Operation -> Kont -> Maybe (Kont, Clause, Env, Kont)
splitAtHandler effect operation = go []
  where
    go _ [] = Nothing
    go acc (FMark h henv : rest)
      | hEffect h == effect,
        Just clause <- findClause operation h =
          Just (reverse (FMark h henv : acc), clause, henv, rest)
    go acc (f : rest) = go (f : acc) rest

findClause :: Operation -> Handler -> Maybe Clause
findClause operation handler =
  find ((== operation) . cOperation) (hClauses handler)

-- | One handler serves a whole effect. It supplies a clause for every
-- operation the effect declares, and an optional return clause.
data Handler
  = Handler
  { hEffect :: Effect,
    hReturn :: Maybe (Identifier, Expr),
    hClauses :: [Clause]
  }
  deriving (Eq, Ord, Show)

-- | One operation of a handler. @cContinuation@ is bound to the captured
-- continuation, so the clause body decides whether and how often to resume.
data Clause
  = Clause
  { cOperation :: Operation,
    cParam :: Identifier,
    cContinuation :: Identifier,
    cBody :: Expr
  }
  deriving (Eq, Ord, Show)

-- | An effect is a named group of operations, the way a typeclass is a named
-- group of methods. Rows will track the group, not the operation.
data EffectDecl
  = EffectDecl
  { edName :: Effect,
    edOps :: [OpSig]
  }
  deriving (Eq, Ord, Show)

data OpSig
  = OpSig
  { opName :: Operation,
    opParam :: Ty,
    opResult :: Ty
  }
  deriving (Eq, Ord, Show)

-- | Declarations, then one expression to run.
data Program
  = Program
  { pDecls :: [EffectDecl],
    pBody :: Expr
  }
  deriving (Eq, Ord, Show)

-- | The machine ignores these. They are here so the parser is written once.
-- Phase 2 adds an effect row to TFun and a proper type variable.
data Ty
  = TInt
  | TUnit
  | TVar String
  | TFun Ty Ty
  deriving (Eq, Ord, Show)

-- | The effect label. Handlers match on this.
newtype Effect = Effect String
  deriving newtype (Eq, Ord, Show)

-- | One operation within an effect. @perform@ names this.
newtype Operation = Operation String
  deriving newtype (Eq, Ord, Show)

newtype Identifier = Identifier String
  deriving newtype (Eq, Ord, Show)

data Lit
  = LInt Int
  | LUnit
  deriving (Eq, Ord)

instance Show Lit where
  show (LInt i) = show i
  show LUnit = "()"

data EvalError
  = VarNotFound Identifier
  | ExpectedFunctionValue Value
  deriving (Eq, Ord, Show)
