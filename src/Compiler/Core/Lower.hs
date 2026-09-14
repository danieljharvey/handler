-- | Lower the surface tree into Core.
--
-- Three things happen at once, because each one is a walk of the same tree.
--
-- 1. A-normal form. Every operand becomes an atom, so an application, a
--    primitive and a @perform@ hold no half-evaluated work. That is what
--    removes three of the machine's frames.
-- 2. Unique names. Shadowing is gone, so two 'Name's are equal exactly when
--    they name the same binder.
-- 3. A total return clause. An absent one becomes @return x -> x@.
--
-- The order of evaluation does not change. An application still evaluates
-- the function before the argument, and a primitive still goes left to
-- right, because that is the order the lets are laid down in.
module Compiler.Core.Lower
  ( lowerProgram,
    LowerError (..),
    renderLowerError,
  )
where

import Compiler.Core.Types
import Compiler.Types
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State.Strict (State, evalState, gets, modify')
import Data.Map qualified as M
import Data.Text (Text)

-- | What a surface name has been renamed to.
type Scope = M.Map Identifier Name

-- | This can only fire on a tree the typechecker has already accepted, so it
-- means a bug in this file, not in the input.
data LowerError = UnboundInLowering Span Identifier
  deriving (Eq, Ord, Show)

renderLowerError :: Text -> LowerError -> String
renderLowerError source (UnboundInLowering ann (Identifier identifier)) =
  renderPosition source ann
    <> ": internal error: "
    <> identifier
    <> " reached lowering without a binder"

newtype Lower a = Lower (ExceptT LowerError (State Int) a)
  deriving newtype (Functor, Applicative, Monad)

runLower :: Lower a -> Either LowerError a
runLower (Lower action) = evalState (runExceptT action) 0

-- | A new name. The hint is for reading a dump; it takes no part in equality.
fresh :: String -> Lower Name
fresh hint = Lower $ do
  unique <- gets id
  modify' (+ 1)
  pure Name {nameUnique = unique, nameHint = hint}

freshFor :: Identifier -> Lower Name
freshFor (Identifier hint) = fresh hint

-- | Rename a binder and hand back the scope its body sees.
bind :: Scope -> Identifier -> Lower (Name, Scope)
bind scope identifier = do
  name <- freshFor identifier
  pure (name, M.insert identifier name scope)

-- | Rename several binders at once, into one scope every body then sees.
bindAll :: Scope -> [Identifier] -> Lower ([Name], Scope)
bindAll scope identifiers = do
  names <- traverse freshFor identifiers
  pure (names, M.union (M.fromList (zip identifiers names)) scope)

lowerProgram :: Program Span -> Either LowerError (CoreProgram Span)
lowerProgram program =
  runLower
    ( CoreProgram (typeTable (pTypes program)) (pDecls program)
        <$> lower mempty (pBody program)
    )

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

lower :: Scope -> Expr Span -> Lower (Core Span)
lower scope (Expr ann body) = case body of
  Lit lit -> pure (Core ann (CAtom (ALit lit)))
  Var identifier -> case M.lookup identifier scope of
    Nothing -> throwLower (UnboundInLowering ann identifier)
    Just name -> pure (Core ann (CAtom (AVar name)))
  Lambda identifier lambdaBody -> do
    (name, inner) <- bind scope identifier
    Core ann . CLam name <$> lower inner lambdaBody
  -- The bound expression is lowered in the outer scope, so a let does not
  -- see its own name.
  Let identifier _ bound letBody -> do
    bound' <- lower scope bound
    (name, inner) <- bind scope identifier
    Core ann . CLet name bound' <$> lower inner letBody
  -- Every name of the group is bound before any body is lowered, so each
  -- body sees all of them. The parameter is bound after the names, so a
  -- parameter of the same name shadows one. That is what the machine does.
  LetRec group letBody -> do
    (names, outer) <- bindAll scope (map rbName group)
    lowered <- traverse (recBinding outer) (zip names group)
    Core ann . CLetRec lowered <$> lower outer letBody
    where
      recBinding outer (name, b) = do
        (param, inner) <- bind outer (rbParam b)
        (,,) name param <$> lower inner (rbBody b)
  App fn arg -> do
    (fnAtom, wrapFn) <- atomise scope fn
    (argAtom, wrapArg) <- atomise scope arg
    pure (wrapFn (wrapArg (Core ann (CApp fnAtom argAtom))))
  Prim op operands -> do
    lowered <- traverse (atomise scope) operands
    let wraps = foldr ((.) . snd) id lowered
    pure (wraps (Core ann (CPrim op (map fst lowered))))
  -- The fields are lowered in the order they were written, so their effects
  -- still run left to right. Only the finished list is sorted.
  Record fields -> do
    lowered <- traverse (atomiseField scope) fields
    let wraps = foldr ((.) . snd) id lowered
    pure (wraps (Core ann (CRecord (sortFields (map fst lowered)))))
  Field record name -> do
    (recordAtom, wrapRecord) <- atomise scope record
    pure (wrapRecord (Core ann (CField recordAtom name)))
  Variant name payload -> do
    (payloadAtom, wrapPayload) <- atomise scope payload
    pure (wrapPayload (Core ann (CVariant name payloadAtom)))
  Match subject arms -> do
    (subjectAtom, wrapSubject) <- atomise scope subject
    lowered <- traverse (lowerArm scope) arms
    pure (wrapSubject (Core ann (CMatch subjectAtom lowered)))
  If condition this that -> do
    (conditionAtom, wrapCondition) <- atomise scope condition
    this' <- lower scope this
    that' <- lower scope that
    pure (wrapCondition (Core ann (CIf conditionAtom this' that')))
  Perform effect operation arg -> do
    (argAtom, wrapArg) <- atomise scope arg
    pure (wrapArg (Core ann (CPerform effect operation argAtom)))
  Handle handleBody handler -> do
    handleBody' <- lower scope handleBody
    Core ann . CHandle handleBody' <$> lowerHandler ann scope handler

lowerArm :: Scope -> Arm (Expr Span) -> Lower (Label, Name, Core Span)
lowerArm scope arm = do
  (bound, inner) <- bind scope (armBind arm)
  (,,) (armCase arm) bound <$> lower inner (armBody arm)

atomiseField ::
  Scope -> (Label, Expr Span) -> Lower ((Label, Atom), Core Span -> Core Span)
atomiseField scope (name, expr) = do
  (atom, wrap) <- atomise scope expr
  pure ((name, atom), wrap)

-- | Lower an expression to an atom.
--
-- The second half wraps whatever comes next in the @let@ that binds the
-- atom. An expression that is already an atom needs no binding, so it wraps
-- with 'id'.
atomise :: Scope -> Expr Span -> Lower (Atom, Core Span -> Core Span)
atomise scope expr = do
  core <- lower scope expr
  case coreBody core of
    CAtom atom -> pure (atom, id)
    _ -> do
      name <- fresh "t"
      pure (AVar name, Core (exprAnn expr) . CLet name core)

-------------------------------------------------------------------------------
-- handlers
-------------------------------------------------------------------------------

-- | The return clause stops being optional here.
--
-- An absent one is @return x -> x@, which is what the machine already does
-- when it pops a mark with no clause. The made-up binder takes the span of
-- the whole @handle@, because it comes from no input.
lowerHandler ::
  Span -> Scope -> Handler (Expr Span) -> Lower (CoreHandler (Core Span))
lowerHandler ann scope handler = do
  chReturn <- case hReturn handler of
    Just (identifier, returnBody) -> do
      (name, inner) <- bind scope identifier
      (,) name <$> lower inner returnBody
    Nothing -> do
      name <- fresh "x"
      pure (name, Core ann (CAtom (AVar name)))
  chClauses <- traverse (lowerClause scope) (hClauses handler)
  pure CoreHandler {chEffect = hEffect handler, chReturn, chClauses}

-- | The parameter is bound after the continuation, so a parameter of the
-- same name shadows it. That is what the machine does.
lowerClause :: Scope -> Clause (Expr Span) -> Lower (CoreClause (Core Span))
lowerClause scope clause = do
  (ccContinuation, withK) <- bind scope (cContinuation clause)
  (ccParam, inner) <- bind withK (cParam clause)
  ccBody <- lower inner (cBody clause)
  pure CoreClause {ccOperation = cOperation clause, ccParam, ccContinuation, ccBody}

throwLower :: LowerError -> Lower a
throwLower = Lower . throwError
