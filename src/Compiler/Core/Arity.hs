-- | Calls that supply every argument at once.
--
-- @let rec loop n acc = ..@ is a function of one argument that answers
-- another, so @loop (n - 1) (acc + 1)@ is two applications. The first builds
-- a closure only for the second to enter it. When the call can see which
-- function it is calling, and gives it every argument it takes, the closure
-- is not needed: this pass turns the two applications into one 'CCall'.
--
-- A function of one argument is called the same way. There is no closure to
-- save, but the call names its code, so it is direct and its argument can be
-- a plain number, rather than a call through '$apply' to whatever a value
-- turns out to hold.
--
-- A function's arity is how many lambdas its definition starts with, one
-- straight inside the other. A @let@ between two of them stops the count,
-- because then the first application does work of its own.
--
-- The rewrite moves the first application later, to where the last one is.
-- That is safe because applying a function of more than one argument to its
-- first only builds a closure. It performs nothing and it cannot fail, so no
-- program can tell when it happened. The arguments are atoms, and every name
-- is unique, so each one means the same thing at the later place.
module Compiler.Core.Arity (saturate, arity, arities, called, pureFunctions, pureUnder) where

import Compiler.Core.Types
import Data.Map qualified as M
import Data.Set qualified as S

-- | Rewrite every saturated call of a known function.
saturate :: CoreProgram a -> CoreProgram a
saturate program =
  program {cpBody = rewrite (arities (cpBody program)) (cpBody program)}

-- | Every function some 'CCall' calls. Only these need an entry that takes
-- every argument at once.
called :: Core a -> S.Set Name
called core@(Core _ body) = here <> foldMap called (children core)
  where
    here = case body of
      CCall fn _ -> S.singleton fn
      _ -> mempty

-- | The functions that, given every argument, can never perform anything a
-- handler outside them would serve.
--
-- Such a call has nothing to capture across it, so it can run on the Wasm
-- stack and hand its answer straight back, instead of pushing a frame.
--
-- The test is on what the body does once every argument is in: no
-- @perform@, no @handle@, no call of a value whose code is not known, and no
-- direct call of a function that is not on this list. Building a closure is
-- not running it, so a lambda's body does not count. It is a fixpoint, so a
-- function that calls itself starts on the list and stays if nothing else
-- takes it off. It is conservative: a function with a handler inside it is
-- left off even when nothing escapes.
pureFunctions :: Core a -> S.Set Name
pureFunctions program = go (M.keysSet bodies)
  where
    known = arities program
    bodies = M.fromList (definitions program)
    go candidates =
      let kept = M.keysSet (M.filter (pureUnder known candidates) (M.restrictKeys bodies candidates))
       in if kept == candidates then candidates else go kept

-- | Whether running a term can perform nothing, given the arity of every
-- known function and which of them are pure. See 'pureFunctions'.
pureUnder :: M.Map Name Int -> S.Set Name -> Core a -> Bool
pureUnder known candidates = go
  where
    go (Core _ body) = case body of
      CPerform {} -> False
      CAnswerHolding {} -> False
      CHandle {} -> False
      -- Applying a function of more than one argument to its first only
      -- builds a closure.
      CApp (AVar fn) _ -> maybe False (> 1) (M.lookup fn known)
      CApp _ _ -> False
      CCall fn _ -> fn `S.member` candidates
      CLam {} -> True
      CLetRec _ rest -> go rest
      other -> all go (foldr (:) [] other)

-- | Every function's body once all its arguments are in, by name.
definitions :: Core a -> [(Name, Core a)]
definitions core@(Core _ body) = here <> concatMap definitions (children core)
  where
    here = case body of
      CLetRec group _ -> [(name, innermost lambdaBody) | (name, _, lambdaBody) <- group]
      CLet name bound _ | arity bound >= 1 -> [(name, innermost bound)]
      _ -> []
    innermost (Core _ (CLam _ inner)) = innermost inner
    innermost other = other

-- | How many lambdas a term starts with.
arity :: Core a -> Int
arity (Core _ body) = case body of
  CLam _ inner -> 1 + arity inner
  _ -> 0

-- | Every function, by name, with how many arguments it takes. Names are
-- unique, so one map serves the whole program.
arities :: Core a -> M.Map Name Int
arities core@(Core _ body) = here <> foldMap arities (children core)
  where
    here = case body of
      CLetRec group _ -> mconcat [function name (1 + arity lambdaBody) | (name, _, lambdaBody) <- group]
      CLet name bound _ -> function name (arity bound)
      _ -> mempty
    function name n
      | n >= 1 = M.singleton name n
      | otherwise = mempty

rewrite :: M.Map Name Int -> Core a -> Core a
rewrite known = go
  where
    go core@(Core ann body) = case body of
      CLet t bound rest
        | CApp (AVar fn) first <- coreBody bound,
          Just n <- M.lookup fn known,
          n >= 2,
          uses t rest == 1,
          Just rest' <- chase fn n [first] t rest ->
            go rest'
      -- One argument is every argument.
      CApp (AVar fn) arg
        | M.lookup fn known == Just 1 -> Core ann (CCall fn [arg])
      _ -> Core ann (go <$> coreBody core)

    -- Follow the one place @t@ is used. @args@ is what has been supplied so
    -- far, in order, and @t@ is what a call with only those would answer.
    chase fn n args t (Core ann body) = case body of
      CApp (AVar t') next
        | t' == t, length args + 1 == n -> Just (Core ann (CCall fn (args <> [next])))
      CLet x bound rest
        | CApp (AVar t') next <- coreBody bound,
          t' == t ->
            if length args + 1 == n
              then Just (Core ann (CLet x (Core (coreAnn bound) (CCall fn (args <> [next]))) rest))
              else
                if uses x rest == 1
                  then chase fn n (args <> [next]) x rest
                  else Nothing
        | uses t bound == 0 -> Core ann . CLet x bound <$> chase fn n args t rest
      CLetRec group rest
        | all (\(_, _, lambdaBody) -> uses t lambdaBody == 0) group -> Core ann . CLetRec group <$> chase fn n args t rest
      -- One branch uses it, so that is the branch it moves into.
      CIf condition this that
        | uses t this == 0 -> Core ann . CIf condition this <$> chase fn n args t that
        | uses t that == 0 -> (\this' -> Core ann (CIf condition this' that)) <$> chase fn n args t this
      CMatch subject arms -> case break (\(_, _, armBody) -> uses t armBody > 0) arms of
        (before, (label, bound, armBody) : after)
          | all (\(_, _, other) -> uses t other == 0) after ->
              (\armBody' -> Core ann (CMatch subject (before <> [(label, bound, armBody')] <> after)))
                <$> chase fn n args t armBody
        _ -> Nothing
      _ -> Nothing

-- | How many times a name is read.
uses :: Name -> Core a -> Int
uses name core@(Core _ body) = here + sum (map (uses name) (children core))
  where
    here = case body of
      CAtom atom -> atom' atom
      CApp fn arg -> atom' fn + atom' arg
      CCall fn args -> (if fn == name then 1 else 0) + sum (map atom' args)
      CPrim _ atoms -> sum (map atom' atoms)
      CRecord fields -> sum (map (atom' . snd) fields)
      CField record _ -> atom' record
      CVariant _ payload -> atom' payload
      CMatch subject _ -> atom' subject
      CIf condition _ _ -> atom' condition
      CPerform _ _ arg -> atom' arg
      CAnswerHolding _ value next -> atom' value + atom' next
      CHandle _ handler -> maybe 0 (atom' . snd) (chState handler)
      _ -> 0
    atom' (AVar other) | other == name = 1
    atom' _ = 0

-- | The terms directly inside one, handler clauses included.
children :: Core a -> [Core a]
children (Core _ body) = foldr (:) [] body
