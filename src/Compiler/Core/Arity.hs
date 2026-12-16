-- | Calls of a function whose definition is known.
--
-- Every call gives a function every argument it takes, so a call needs no
-- closure for the arguments it has not had yet. When the call can see which
-- function it is calling, it can also name its code: this pass turns
-- @f a b@ into a 'CCall', so it is direct and its arguments can be plain
-- numbers, rather than a call through @$apply@ to whatever a value turns out
-- to hold.
--
-- A function's arity is how many parameters its lambda takes.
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
    bodies = M.fromList (definitions program)
    go candidates =
      let kept = M.keysSet (M.filter (pureUnder candidates) (M.restrictKeys bodies candidates))
       in if kept == candidates then candidates else go kept

-- | Whether running a term can perform nothing, given which known functions
-- are pure. A call of a function nothing knows may perform. See
-- 'pureFunctions'.
pureUnder :: S.Set Name -> Core a -> Bool
pureUnder candidates = go
  where
    go (Core _ body) = case body of
      CPerform {} -> False
      CAnswerHolding {} -> False
      CHandle {} -> False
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
      CLetRec group _ -> [(name, lambdaBody) | (name, _, lambdaBody) <- group]
      CLet name (Core _ (CLam _ inner)) _ -> [(name, inner)]
      _ -> []

-- | How many parameters a term takes, if it is a lambda.
arity :: Core a -> Int
arity (Core _ body) = case body of
  CLam params _ -> length params
  _ -> 0

-- | Every function, by name, with how many arguments it takes. Names are
-- unique, so one map serves the whole program.
arities :: Core a -> M.Map Name Int
arities core@(Core _ body) = here <> foldMap arities (children core)
  where
    here = case body of
      CLetRec group _ -> mconcat [function name (length params) | (name, params, _) <- group]
      CLet name bound _ -> function name (arity bound)
      _ -> mempty
    function name n
      | n >= 1 = M.singleton name n
      | otherwise = mempty

rewrite :: M.Map Name Int -> Core a -> Core a
rewrite known = go
  where
    go core@(Core ann body) = case body of
      CApp (AVar fn) args
        | M.lookup fn known == Just (length args) -> Core ann (CCall fn args)
      _ -> Core ann (go <$> coreBody core)

-- | The terms directly inside one, handler clauses included.
children :: Core a -> [Core a]
children (Core _ body) = foldr (:) [] body
