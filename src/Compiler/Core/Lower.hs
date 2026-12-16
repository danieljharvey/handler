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
import Compiler.Typecheck.Types (Type, Typed (..))
import Compiler.Types
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State.Strict (State, evalState, gets, modify')
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T

-- | What a surface name has been renamed to.
type Scope = M.Map Identifier Name

-- | This can only fire on a tree the typechecker has already accepted, so it
-- means a bug in this file, not in the input.
data LowerError
  = UnboundInLowering Span Identifier
  | -- | The typechecker records a type for every name a node binds. A node
    -- with too few means the two files disagree about the order.
    MissingBinderType Span
  | -- | The typechecker turns every spread into the record it builds, so
    -- one here means it missed one.
    SpreadInLowering Span
  deriving (Eq, Ord, Show)

renderLowerError :: Text -> LowerError -> String
renderLowerError source = \case
  UnboundInLowering ann (Identifier identifier) ->
    renderPosition source ann
      <> ": internal error: "
      <> T.unpack identifier
      <> " reached lowering without a binder"
  MissingBinderType ann ->
    renderPosition source ann
      <> ": internal error: a binder reached lowering without a type"
  SpreadInLowering ann ->
    renderPosition source ann
      <> ": internal error: a spread reached lowering, and the typechecker builds every one out"

newtype Lower a = Lower (ExceptT LowerError (State Int) a)
  deriving newtype (Functor, Applicative, Monad)

runLower :: Lower a -> Either LowerError a
runLower (Lower action) = evalState (runExceptT action) 0

-- | A new name. The hint is for reading a dump; it takes no part in equality.
fresh :: String -> Type -> Lower Name
fresh hint ty = Lower $ do
  unique <- gets id
  modify' (+ 1)
  pure Name {nameUnique = unique, nameHint = hint, nameType = ty}

freshFor :: Identifier -> Type -> Lower Name
freshFor (Identifier hint) = fresh (T.unpack hint)

-- | Rename a binder and hand back the scope its body sees.
bind :: Scope -> Identifier -> Type -> Lower (Name, Scope)
bind scope identifier ty = do
  name <- freshFor identifier ty
  pure (name, M.insert identifier name scope)

-- | The type of the @index@th name a node binds. See 'typedBinders'.
binder :: Typed -> Int -> Lower Type
binder ann index = case drop index (typedBinders ann) of
  (ty : _) -> pure ty
  [] -> throwLower (MissingBinderType (typedSpan ann))

-- | Rename a lambda's parameters, in order. A later one of the same name
-- hides an earlier one.
bindInOrder :: Scope -> [(Identifier, Type)] -> Lower ([Name], Scope)
bindInOrder scope = \case
  [] -> pure ([], scope)
  ((identifier, ty) : rest) -> do
    (name, inner) <- bind scope identifier ty
    (names, final) <- bindInOrder inner rest
    pure (name : names, final)

-- | Rename several binders at once, into one scope every body then sees.
bindAll :: Scope -> [(Identifier, Type)] -> Lower ([Name], Scope)
bindAll scope identifiers = do
  names <- traverse (uncurry freshFor) identifiers
  pure (names, M.union (M.fromList (zip (map fst identifiers) names)) scope)

-- | Lower a program the typechecker has accepted. Every node keeps its type,
-- and every name gets the type of what it binds.
lowerProgram :: Program Typed -> Either LowerError (CoreProgram Ann)
lowerProgram program =
  runLower
    ( CoreProgram (typeTable (pTypes program)) (pDecls program)
        <$> lower mempty (pBody program)
    )

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

lower :: Scope -> Expr Typed -> Lower (Core Ann)
lower scope (Expr typed body) = case body of
  Lit lit -> pure (Core ann (CAtom (ALit lit)))
  Spread {} -> throwLower (SpreadInLowering span')
  Var identifier -> case M.lookup identifier scope of
    Nothing -> throwLower (UnboundInLowering span' identifier)
    Just name -> pure (Core ann (CAtom (AVar name)))
  Lambda params lambdaBody -> do
    types <- traverse (binder typed) [0 .. length params - 1]
    (names, inner) <- bindInOrder scope (zip (map fst params) types)
    Core ann . CLam names <$> lower inner lambdaBody
  -- The bound expression is lowered in the outer scope, so a let does not
  -- see its own name.
  Let identifier _ bound letBody -> do
    bound' <- lower scope bound
    (name, inner) <- bind scope identifier =<< binder typed 0
    Core ann . CLet name bound' <$> lower inner letBody
  -- Every name of the group is bound before any body is lowered, so each
  -- body sees all of them. The parameter is bound after the names, so a
  -- parameter of the same name shadows one. That is what the machine does.
  -- The binders come as each function and then its parameters.
  LetRec group letBody -> do
    let starts = scanl (\at b -> at + 1 + length (rbParams b)) 0 group
    selves <- traverse (binder typed) (take (length group) starts)
    (names, outer) <- bindAll scope (zip (map rbName group) selves)
    lowered <- traverse (recBinding outer) (zip3 starts names group)
    Core ann . CLetRec lowered <$> lower outer letBody
    where
      recBinding outer (start, name, b) = do
        types <- traverse (binder typed) [start + 1 .. start + length (rbParams b)]
        (params, inner) <- bindInOrder outer (zip (rbParams b) types)
        (,,) name params <$> lower inner (rbBody b)
  -- The function, then each argument, left to right.
  App fn args -> do
    (fnAtom, wrapFn) <- atomise scope fn
    lowered <- traverse (atomise scope) args
    let wraps = foldr ((.) . snd) id lowered
    pure (wrapFn (wraps (Core ann (CApp fnAtom (map fst lowered)))))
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
    lowered <-
      traverse
        (\(index, arm) -> lowerArm scope arm =<< binder typed index)
        (zip [0 ..] arms)
    pure (wrapSubject (Core ann (CMatch subjectAtom lowered)))
  If condition this that -> do
    (conditionAtom, wrapCondition) <- atomise scope condition
    this' <- lower scope this
    that' <- lower scope that
    pure (wrapCondition (Core ann (CIf conditionAtom this' that')))
  Perform effect operation arg -> do
    (argAtom, wrapArg) <- atomise scope arg
    pure (wrapArg (Core ann (CPerform effect operation argAtom)))
  -- What the handler holds first is an operand like any other, worked out
  -- before the body runs. Its name is for the clauses, not for the body.
  Handle handleBody handler -> do
    handleBody' <- lower scope handleBody
    case hState handler of
      Nothing -> Core ann . CHandle handleBody' <$> lowerHandler typed scope Nothing handler
      Just (identifier, initial) -> do
        (initialAtom, wrapInitial) <- atomise scope initial
        heldType <- binder typed (1 + 2 * length (hClauses handler))
        (name, inner) <- bind scope identifier heldType
        wrapInitial . Core ann . CHandle handleBody'
          <$> lowerHandler typed inner (Just (name, initialAtom)) handler
  where
    span' = typedSpan typed
    ann = Ann span' (typedType typed)

lowerArm :: Scope -> Arm (Expr Typed) -> Type -> Lower (Label, Name, Core Ann)
lowerArm scope arm ty = do
  (bound, inner) <- bind scope (armBind arm) ty
  (,,) (armCase arm) bound <$> lower inner (armBody arm)

atomiseField ::
  Scope -> (Label, Expr Typed) -> Lower ((Label, Atom), Core Ann -> Core Ann)
atomiseField scope (name, expr) = do
  (atom, wrap) <- atomise scope expr
  pure ((name, atom), wrap)

-- | Lower an expression to an atom.
--
-- The second half wraps whatever comes next in the @let@ that binds the
-- atom. An expression that is already an atom needs no binding, so it wraps
-- with 'id'. The @let@ answers what comes next answers, so it takes that
-- type and not the type of the atom.
atomise :: Scope -> Expr Typed -> Lower (Atom, Core Ann -> Core Ann)
atomise scope expr = do
  core <- lower scope expr
  case coreBody core of
    CAtom atom -> pure (atom, id)
    _ -> do
      name <- fresh "t" (typedType (exprAnn expr))
      let wrap rest =
            Core
              (Ann (typedSpan (exprAnn expr)) (annType (coreAnn rest)))
              (CLet name core rest)
      pure (AVar name, wrap)

-------------------------------------------------------------------------------
-- handlers
-------------------------------------------------------------------------------

-- | The return clause stops being optional here.
--
-- An absent one is @return x -> x@, which is what the machine already does
-- when it pops a mark with no clause. The made-up binder takes the span of
-- the whole @handle@, because it comes from no input.
lowerHandler ::
  Typed -> Scope -> Maybe (Name, Atom) -> Handler (Expr Typed) -> Lower (CoreHandler (Core Ann))
lowerHandler typed scope chState handler = do
  returnType <- binder typed 0
  chReturn <- case hReturn handler of
    Just (identifier, returnBody) -> do
      (name, inner) <- bind scope identifier returnType
      (,) name <$> lower inner returnBody
    Nothing -> do
      name <- fresh "x" returnType
      pure (name, Core (Ann (typedSpan typed) returnType) (CAtom (AVar name)))
  chClauses <-
    traverse
      ( \(index, clause) -> do
          param <- binder typed (1 + 2 * index)
          continuation <- binder typed (2 + 2 * index)
          lowerClause scope clause param continuation
      )
      (zip [0 ..] (hClauses handler))
  pure CoreHandler {chEffect = hEffect handler, chState, chReturn, chClauses}

-- | The parameter is bound after the continuation, so a parameter of the
-- same name shadows it. That is what the machine does.
lowerClause ::
  Scope -> Clause (Expr Typed) -> Type -> Type -> Lower (CoreClause (Core Ann))
lowerClause scope clause paramType continuationType = do
  (ccContinuation, withK) <- bind scope (cContinuation clause) continuationType
  (ccParam, inner) <- bind withK (cParam clause) paramType
  ccBody <- lower inner (cBody clause)
  pure
    CoreClause
      { ccOperation = cOperation clause,
        ccParam,
        ccContinuation,
        ccBody,
        ccInPlace = False
      }

throwLower :: LowerError -> Lower a
throwLower = Lower . throwError
