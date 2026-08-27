module Compiler
  ( steps,
    stepsPrintWriter,
    Value (..),
    Expr (..),
    Lit (..),
    Identifier (..),
    Effect (..),
    Handler (..),
    State (..),
    Step (..),
    Env (..),
  )
where

import Data.Map qualified as M

data Expr
  = Var Identifier
  | Lit Lit
  | Lambda Identifier Expr
  | App Expr Expr
  | Let Identifier Expr Expr
  | Perform Effect Expr
  | Handle Expr Handler
  deriving (Eq, Ord, Show)

-- return value from evaluation
data Value
  = VLit Lit
  | VClosure Env Identifier Expr
  | VCont Kont
  deriving (Eq, Ord )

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
  | FPerform Effect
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
  | Blocked Effect Value Kont
  | Stuck EvalError
  deriving (Eq, Ord, Show)

steps :: State -> Step
steps state =
  case step state of
    More nextState -> steps nextState
    other -> other

-- steps but we implement shitty "print"
stepsPrintWriter :: State -> ([String], Step)
stepsPrintWriter state
  = go [] state 
  where 
    go :: [String] -> State -> ([String],Step)
    go writer state' =
      case steps state' of
        -- if we encounter IO printing, add it to our "writer" and continue
        Blocked (Effect "print") v frames -> 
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
step (Apply val (FMark _ _ : k)) =
  More (Apply val k)
step (Apply val (FFun (VCont captured) : k)) =
  More (Apply val (captured <> k))
step (Eval (Perform effect arg) env k) =
  More (Eval arg env (FPerform effect : k))
step (Apply val (FPerform effect : k)) =
  case splitAtHandler effect k of
    Nothing -> Blocked effect val k
    Just (captured, handler, henv, rest) ->
      let env =
            envWithBinding
              (hParam handler)
              val
              (envWithBinding (hContinuation handler) (VCont captured) henv)
       in More (Eval (hBody handler) env rest)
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

-- | Find the innermost handler for the effect, then split the continuation
-- at it.
--
-- The captured continuation keeps the FMark, so a resume reinstalls the
-- handler. These are deep handlers. Drop the FMark and they become shallow,
-- and then a handler serves one perform only.
splitAtHandler :: Effect -> Kont -> Maybe (Kont, Handler, Env, Kont)
splitAtHandler effect = go []
  where
    go _ [] = Nothing
    go acc (FMark h henv : rest)
      | hEffect h == effect = Just (reverse (FMark h henv : acc), h, henv, rest)
    go acc (f : rest) = go (f : acc) rest

data Handler
  = Handler
  { hEffect :: Effect,
    hParam :: Identifier,
    hContinuation :: Identifier,
    hBody :: Expr
  }
  deriving (Eq, Ord, Show)

newtype Identifier = Identifier String
  deriving newtype (Eq, Ord, Show)

newtype Effect = Effect String
  deriving newtype (Eq, Ord, Show)

data Lit
  = LInt Int
  | LUnit
  deriving (Eq, Ord )

instance Show Lit where 
  show (LInt i) = show i
  show LUnit = "()"

data EvalError
  = VarNotFound Identifier
  | ExpectedFunctionValue Value
  deriving (Eq, Ord, Show)
