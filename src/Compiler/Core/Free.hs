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
    freeVarsOfRecursive,
  )
where

import Compiler.Core.Types
import Data.Set qualified as S

freeVars :: Core a -> S.Set Name
freeVars (Core _ body) = case body of
  CAtom atom -> ofAtom atom
  CLam param lambdaBody -> S.delete param (freeVars lambdaBody)
  CLet name bound letBody ->
    freeVars bound <> S.delete name (freeVars letBody)
  -- The name is in scope in both halves. The parameter is in scope in the
  -- lambda body alone.
  CLetRec name param lambdaBody letBody ->
    S.delete name (S.delete param (freeVars lambdaBody) <> freeVars letBody)
  CApp fn arg -> ofAtom fn <> ofAtom arg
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

-- | What a lambda must capture: everything its body uses but the parameter.
freeVarsOfLambda :: Name -> Core a -> S.Set Name
freeVarsOfLambda param lambdaBody = S.delete param (freeVars lambdaBody)

-- | The same for a recursive function.
--
-- Its own name is not captured. A closure knows its own code, so phase 4
-- rebinds the name when the closure is entered, the way 'CVRecClosure' does
-- today.
freeVarsOfRecursive :: Name -> Name -> Core a -> S.Set Name
freeVarsOfRecursive self param lambdaBody =
  S.delete self (freeVarsOfLambda param lambdaBody)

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
