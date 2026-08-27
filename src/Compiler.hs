{-# LANGUAGE DeriveTraversable #-}

module Compiler
  ( steps,
    stepsPrintWriter,
    Span (..),
    mergeSpan,
    Value (..),
    Expr (..),
    ExprF (..),
    Lit (..),
    Ty (..),
    TyVar (..),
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

-------------------------------------------------------------------------------
-- annotations
-------------------------------------------------------------------------------

-- | A range of the input, as byte offsets.
--
-- @spanEnd@ is where the next token starts, so it includes any whitespace and
-- comments that follow the node. Use @spanStart@ to point at an error.
data Span = Span
  { spanStart :: Int,
    spanEnd :: Int
  }
  deriving (Eq, Ord, Show)

-- | The span from the start of the first to the end of the second.
mergeSpan :: Span -> Span -> Span
mergeSpan (Span start _) (Span _ end) = Span start end

-------------------------------------------------------------------------------
-- syntax
-------------------------------------------------------------------------------

-- | One layer of the syntax tree. The recursion is in the parameter, so
-- Functor, Foldable and Traversable give you the generic walks.
data ExprF e
  = Var Identifier
  | Lit Lit
  | Lambda Identifier e
  | App e e
  | Let Identifier e e
  | -- | The effect label is resolved from the declarations, so the machine
    -- never needs a signature environment. The parser fills it in.
    Perform Effect Operation e
  | Handle e (Handler e)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | A tree with one annotation on every node. @Expr Span@ comes out of the
-- parser. @Expr ()@ is the same tree with the annotations thrown away.
data Expr a = Expr
  { exprAnn :: a,
    exprBody :: ExprF (Expr a)
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One handler serves a whole effect. It supplies a clause for every
-- operation the effect declares, and an optional return clause.
data Handler e = Handler
  { hEffect :: Effect,
    hReturn :: Maybe (Identifier, e),
    hClauses :: [Clause e]
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One operation of a handler. @cContinuation@ is bound to the captured
-- continuation, so the clause body decides whether and how often to resume.
data Clause e = Clause
  { cOperation :: Operation,
    cParam :: Identifier,
    cContinuation :: Identifier,
    cBody :: e
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | An effect is a named group of operations, the way a typeclass is a named
-- group of methods. Rows will track the group, not the operation.
-- | Declarations carry their own span, because a name clash between two of
-- them has no expression to point at.
data EffectDecl = EffectDecl
  { edSpan :: Span,
    edName :: Effect,
    edOps :: [OpSig]
  }
  deriving (Eq, Ord, Show)

data OpSig = OpSig
  { opSpan :: Span,
    opName :: Operation,
    opParam :: Ty,
    opResult :: Ty
  }
  deriving (Eq, Ord, Show)

-- | Declarations, then one expression to run.
data Program a = Program
  { pDecls :: [EffectDecl],
    pBody :: Expr a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | The machine ignores these. They are here so the parser is written once.
-- Phase 2 adds an effect row to TFun and a proper type variable.
data Ty
  = TInt
  | TUnit
  | TVar TyVar
  | TFun Ty Ty
  deriving (Eq, Ord, Show)

-- | The effect label. Handlers match on this.
newtype Effect = Effect String
  deriving newtype (Eq, Ord, Show)

-- | One operation within an effect. @perform@ names this.
newtype Operation = Operation String
  deriving newtype (Eq, Ord, Show)

-- | The name of a type variable in a signature.
newtype TyVar = TyVar String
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

-------------------------------------------------------------------------------
-- machine
-------------------------------------------------------------------------------

-- return value from evaluation
data Value a
  = VLit Lit
  | VClosure (Env a) Identifier (Expr a)
  | VCont (Kont a)
  deriving (Eq, Ord)

instance Show (Value a) where
  show (VLit l) = show l
  show (VClosure _ _ _) = "VClosure"
  show (VCont _) = "VCont"

newtype Env a = Env (M.Map Identifier (Value a))
  deriving newtype (Eq, Ord, Show)

data Frame a
  = FArg (Env a) (Expr a)
  | FFun (Value a)
  | FLet Identifier (Env a) (Expr a)
  | FPerform Effect Operation
  | FMark (Handler (Expr a)) (Env a)
  deriving (Eq, Ord, Show)

type Kont a = [Frame a]

data State a
  = Eval (Expr a) (Env a) (Kont a)
  | Apply (Value a) (Kont a)
  deriving (Eq, Ord, Show)

data Step a
  = More (State a)
  | Done (Value a)
  | Blocked Effect Operation (Value a) (Kont a)
  | Stuck (EvalError a)
  deriving (Eq, Ord, Show)

steps :: State a -> Step a
steps state =
  case step state of
    More nextState -> steps nextState
    other -> other

-- steps but we implement shitty "print"
stepsPrintWriter :: State a -> ([String], Step a)
stepsPrintWriter state =
  go [] state
  where
    go writer state' =
      case steps state' of
        -- if we encounter IO printing, add it to our "writer" and continue
        Blocked _ (Operation "print") v frames ->
          go (show v : writer) (Apply (VLit LUnit) frames)
        other -> (writer, other)

step :: State a -> Step a
step (Apply val []) = Done val
step (Eval (Expr _ (Lit l)) _ k) = More (Apply (VLit l) k)
step (Eval (Expr _ (Var v)) (Env env) k) =
  case M.lookup v env of
    Just val -> More (Apply val k)
    Nothing -> Stuck (VarNotFound v)
step (Eval (Expr _ (Handle expr handler)) env k) =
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
step (Eval (Expr _ (Perform effect operation arg)) env k) =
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
step (Eval (Expr _ (Lambda identifier body)) env k) =
  More (Apply (VClosure env identifier body) k)
step (Eval (Expr _ (App fn arg)) env k) =
  More (Eval fn env (FArg env arg : k))
step (Apply fnVal (FArg env arg : k)) =
  More (Eval arg env (FFun fnVal : k))
step (Apply argVal (FFun (VClosure cenv identifier body) : k)) =
  More (Eval body (envWithBinding identifier argVal cenv) k)
step (Apply _ (FFun other : _)) =
  Stuck (ExpectedFunctionValue other)
step (Eval (Expr _ (Let identifier bound body)) env k) =
  More (Eval bound env (FLet identifier env body : k))
step (Apply val (FLet identifier env body : k)) =
  More (Eval body (envWithBinding identifier val env) k)

envWithBinding :: Identifier -> Value a -> Env a -> Env a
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
  Effect -> Operation -> Kont a -> Maybe (Kont a, Clause (Expr a), Env a, Kont a)
splitAtHandler effect operation = go []
  where
    go _ [] = Nothing
    go acc (FMark h henv : rest)
      | hEffect h == effect,
        Just clause <- findClause operation h =
          Just (reverse (FMark h henv : acc), clause, henv, rest)
    go acc (f : rest) = go (f : acc) rest

findClause :: Operation -> Handler e -> Maybe (Clause e)
findClause operation handler =
  find ((== operation) . cOperation) (hClauses handler)

data EvalError a
  = VarNotFound Identifier
  | ExpectedFunctionValue (Value a)
  deriving (Eq, Ord, Show)
