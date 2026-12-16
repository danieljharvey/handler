-- | The free names of a Core term.
--
-- Phase 4 needs this. A lambda becomes @MkClosure code_id [free vars]@, and
-- the list in the brackets is @freeVars body@ without the parameter.
--
-- Lowering gave every binder a unique name, so this is a plain walk. There
-- is no shadowing to track and no capture to avoid.
module Compiler.Core.Free
  ( freeVars,
    freeVarsOfLambda,
    freeVarsOfGroup,
  )
where

import Compiler.Core.Types
import Data.Set qualified as S

freeVars :: Core a -> S.Set Name
freeVars (Core _ body) = case body of
  CAtom atom -> ofAtom atom
  CLam params lambdaBody -> freeVarsOfLambda params lambdaBody
  CLet name bound letBody ->
    freeVars bound <> S.delete name (freeVars letBody)
  -- Every name of the group is in scope in every body and in the rest. Each
  -- parameter is in scope in its own body alone.
  CLetRec group letBody ->
    foldr
      S.delete
      (foldMap ofBinding group <> freeVars letBody)
      [name | (name, _, _) <- group]
    where
      ofBinding (_, params, lambdaBody) = freeVarsOfLambda params lambdaBody
  CApp fn args -> ofAtom fn <> foldMap ofAtom args
  CCall fn args -> S.insert fn (foldMap ofAtom args)
  CPrim _ atoms -> foldMap ofAtom atoms
  CRecord fields -> foldMap (ofAtom . snd) fields
  CField record _ -> ofAtom record
  CVariant _ payload -> ofAtom payload
  CMatch subject arms ->
    ofAtom subject
      <> foldMap (\(_, bound, armBody) -> S.delete bound (freeVars armBody)) arms
  CIf condition this that ->
    ofAtom condition <> freeVars this <> freeVars that
  CPerform _ _ arg -> ofAtom arg
  CAnswerHolding _ value next -> ofAtom value <> ofAtom next
  CHandle handleBody handler -> freeVars handleBody <> ofHandler handler

-- | What a lambda must capture: everything its body uses but the
-- parameters.
freeVarsOfLambda :: [Name] -> Core a -> S.Set Name
freeVarsOfLambda params lambdaBody = foldr S.delete (freeVars lambdaBody) params

-- | What a whole recursive group needs from outside itself.
--
-- No name of the group is captured. Each closure knows the code block of
-- every other, and they share one environment, so phase 4 builds a sibling
-- from the code it names and the environment it already has.
freeVarsOfGroup :: [(Name, [Name], Core a)] -> S.Set Name
freeVarsOfGroup group =
  foldr S.delete (foldMap ofBinding group) [name | (name, _, _) <- group]
  where
    ofBinding (_, params, lambdaBody) = freeVarsOfLambda params lambdaBody

ofAtom :: Atom -> S.Set Name
ofAtom (ALit _) = mempty
ofAtom (AVar name) = S.singleton name

-- | What a handler holds first is read outside it. The name it holds it
-- under is bound in every clause.
ofHandler :: CoreHandler (Core a) -> S.Set Name
ofHandler handler =
  foldMap (ofAtom . snd) (chState handler)
    <> held (ofReturn (chReturn handler) <> foldMap ofClause (chClauses handler))
  where
    held names = maybe names (\(name, _) -> S.delete name names) (chState handler)
    ofReturn (name, body) = S.delete name (freeVars body)
    ofClause clause =
      S.delete (ccParam clause) $
        S.delete (ccContinuation clause) (freeVars (ccBody clause))
