-- | A perform whose handler is known runs its clause where it is.
--
-- A clause that runs in place ("Compiler.Core.Resume") still costs a search
-- for its handler and a call at every perform. When the compiler can see
-- which handler a perform reaches, the clause body can go in place of the
-- perform, with the perform's argument for the clause's parameter, and
-- neither is needed.
--
-- A perform reaches the handler of a @handle@ it is inside, when nothing
-- between them can move it somewhere else:
--
-- * A lambda can be called anywhere, so inside one nothing is known.
-- * Inside another @handle@, only that handler is known. A clause of it can
--   hand its continuation out of both, and what the continuation does then
--   runs under whatever handles it there. A handler's own continuation puts
--   the handler back, so its own effect is still known.
-- * A recursive function is entered only where it is called. When every
--   call gives it every argument and sees the same handler, its body sees
--   that handler too. Its own calls of itself count, so this is worked out
--   until it does not change.
--
-- Only a clause of a handler that holds nothing goes in, and only where
-- every name it reads is in scope. Every name is unique, so in scope means
-- the same thing it means at the handler.
module Compiler.Core.Known (answerKnown) where

import Compiler.Core.Free (freeVars)
import Compiler.Core.Simplify (freshen, highest, substitute)
import Compiler.Core.Types
import Compiler.Typecheck.Types (Subst (..))
import Compiler.Types (Effect)
import Control.Monad.State (State, evalState)
import Data.Foldable (toList)
import Data.Map qualified as M
import Data.Set qualified as S

-- | The handler each effect is known to reach, by the name its return
-- clause binds, which no other handler has.
type Reached = M.Map Effect (Name, CoreHandler (Core Ann))

answerKnown :: CoreProgram Ann -> CoreProgram Ann
answerKnown program =
  program {cpBody = evalState (walk mempty (freeVars body) body) (1 + highest body)}
  where
    body = cpBody program

walk :: Reached -> S.Set Name -> Core Ann -> State Int (Core Ann)
walk reached scope (Core ann body) = case body of
  CPerform effect operation arg
    | Just (_, handler) <- M.lookup effect reached,
      Nothing <- chState handler,
      [clause] <- [c | c <- chClauses handler, ccOperation c == operation, ccInPlace c],
      S.delete (ccParam clause) (freeVars (ccBody clause)) `S.isSubsetOf` scope ->
        freshen (M.singleton (ccParam clause) arg) (Subst mempty mempty) (ccBody clause)
  CLet name bound rest -> do
    bound' <- walk reached scope bound
    case coreBody bound' of
      CAtom atom -> walk reached scope (substitute (M.singleton name atom) rest)
      _ -> Core ann . CLet name bound' <$> walk reached (S.insert name scope) rest
  CLam param inner -> Core ann . CLam param <$> walk mempty (S.insert param scope) inner
  CLetRec group rest -> do
    let names = S.fromList [name | (name, _, _) <- group]
        scope' = scope <> names
        entry = entered names reached group rest
    group' <-
      traverse
        (\(name, param, lambda) -> (,,) name param <$> enter entry (S.insert param scope') lambda)
        group
    Core ann . CLetRec group' <$> walk reached scope' rest
  CMatch subject arms ->
    Core ann . CMatch subject
      <$> traverse (\(label, bound, chosen) -> (,,) label bound <$> walk reached (S.insert bound scope) chosen) arms
  CHandle inner handler -> do
    inner' <- walk (M.singleton (chEffect handler) (fst (chReturn handler), handler)) scope inner
    -- The clauses run where the handle is, but that is not worth knowing.
    let outside = scope <> S.fromList (binders' handler)
    handler' <- traverse (walk mempty outside) handler
    pure (Core ann (CHandle inner' handler'))
  _ -> Core ann <$> traverse (walk reached scope) body

-- | The run of lambdas a recursive function starts with is entered by a
-- call that gives every argument, and what is under them sees the handlers
-- the calls see.
enter :: Reached -> S.Set Name -> Core Ann -> State Int (Core Ann)
enter reached scope (Core ann body) = case body of
  CLam param inner -> Core ann . CLam param <$> enter reached (S.insert param scope) inner
  _ -> walk reached scope (Core ann body)

-- | The handlers every call of a group sees, its own calls of itself
-- included.
entered :: S.Set Name -> Reached -> [(Name, Name, Core Ann)] -> Core Ann -> Reached
entered names reached group rest = settle (meets (calls names reached rest))
  where
    settle guess =
      let next = meets (guess : concat [calls names guess (afterLambdas lambda) | (_, _, lambda) <- group])
       in if M.keys next == M.keys guess then guess else settle next
    afterLambdas (Core _ (CLam _ inner)) = afterLambdas inner
    afterLambdas other = other

-- | What each mention of one of the names sees. A mention that is not the
-- function of a call giving every argument sees nothing known.
calls :: S.Set Name -> Reached -> Core Ann -> [Reached]
calls names reached (Core _ body) = here <> below
  where
    here = case body of
      CCall fn args -> [reached | S.member fn names] <> [mempty | AVar name <- args, S.member name names]
      _ -> [mempty | name <- mentioned body, S.member name names]
    below = case body of
      CLam _ inner -> calls names mempty inner
      CLetRec group rest -> concat [calls names mempty lambda | (_, _, lambda) <- group] <> calls names reached rest
      CHandle inner handler ->
        calls names (M.singleton (chEffect handler) (fst (chReturn handler), handler)) inner
          <> concatMap (calls names mempty) (toList handler)
      _ -> concatMap (calls names reached) (toList body)

-- | The names a term reads itself, not in what it holds.
mentioned :: CoreF e -> [Name]
mentioned body = [name | AVar name <- atoms]
  where
    atoms = case body of
      CAtom atom -> [atom]
      CApp fn arg -> [fn, arg]
      CCall fn args -> AVar fn : args
      CPrim _ args -> args
      CRecord fields -> map snd fields
      CField record _ -> [record]
      CVariant _ payload -> [payload]
      CMatch subject _ -> [subject]
      CIf condition _ _ -> [condition]
      CPerform _ _ arg -> [arg]
      CAnswerHolding _ value next -> [value, next]
      CHandle _ handler -> map snd (toList (chState handler))
      _ -> []

-- | The handlers all of them see, and nothing if there are none.
meets :: [Reached] -> Reached
meets [] = mempty
meets (first : rest) = foldr meet first rest
  where
    meet a b = M.mapMaybe id (M.intersectionWith same a b)
    same x y = if fst x == fst y then Just x else Nothing

binders' :: CoreHandler e -> [Name]
binders' handler =
  map fst (toList (chState handler))
    <> [fst (chReturn handler)]
    <> concat [[ccParam c, ccContinuation c] | c <- chClauses handler]
