module Compiler (eval, Expr (..), Lit (..), Identifier (..), Effect (..), Handler (..)) where

import Control.Monad.Except
import Control.Monad.Reader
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
  deriving (Eq, Ord, Show)

data EvalError
  = NotImplemented String
  | VarNotFound Identifier
  | ExpectedFunction Expr
  | HandlerNotFound Effect
  deriving (Eq, Ord, Show)

data EvalEnv = EvalEnv
  { eeVars :: M.Map Identifier Expr,
    eeHandlers :: [Handler]
  }

lookupVar :: (MonadError EvalError m, MonadReader EvalEnv m) => Identifier -> m Expr
lookupVar v = do
  vars <- eeVars <$> ask
  case M.lookup v vars of
    Just a -> pure a
    Nothing -> throwError (VarNotFound v)

withBinding :: Identifier -> Expr -> EvalEnv -> EvalEnv
withBinding identifier expr evalEnv =
  evalEnv {eeVars = M.insert identifier expr (eeVars evalEnv)}

eval :: (MonadError EvalError m) => Expr -> m Expr
eval expr = runReaderT (evalInner expr) evalEnv
  where
    evalEnv = EvalEnv {eeVars = mempty, eeHandlers = mempty}

findHandler ::
  ( MonadError EvalError m,
    MonadReader EvalEnv m
  ) =>
  Effect -> m Handler
findHandler effect = do
  handlers <- eeHandlers <$> ask
  firstHandler effect handlers

firstHandler ::
  (MonadError EvalError m) =>
  Effect -> [Handler] -> m Handler
firstHandler effect [] =
  throwError (HandlerNotFound effect)
firstHandler effect (h : hs) =
  if hEffect h == effect
    then pure h
    else firstHandler effect hs

withHandler :: Handler -> EvalEnv -> EvalEnv
withHandler handler evalEnv =
  evalEnv {eeHandlers = handler : eeHandlers evalEnv}

runHandler ::
  ( MonadError EvalError m,
    MonadReader EvalEnv m
  ) =>
  Handler -> Expr -> m Expr
runHandler Handler {hContinuation, hParam, hBody} val =
  let idExpr = Lambda (Identifier "x") (Var (Identifier "x"))
   in local
        (withBinding hParam val)
        (local (withBinding hContinuation idExpr) (evalInner hBody))

evalInner ::
  ( MonadError EvalError m,
    MonadReader EvalEnv m
  ) =>
  Expr -> m Expr
evalInner (Lit l) = pure (Lit l)
evalInner (Var v) = lookupVar v
evalInner (App fn val) = do
  lam <- evalInner fn
  case lam of
    Lambda identifier body ->
      local (withBinding identifier val) (evalInner body)
    other -> throwError (ExpectedFunction other)
evalInner (Lambda identifier body) =
  pure $ Lambda identifier body
evalInner (Perform effect val) = do
  handler <- findHandler effect
  runHandler handler val
evalInner (Handle perf handler) =
  local (withHandler handler) (evalInner perf)
evalInner e = throwError (NotImplemented $ show e)
