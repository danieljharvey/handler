-- | Unification for types and for scoped-label rows.
--
-- The row half is the payload-free specialisation of record row unification.
-- The three moving parts are 'rewriteRow', which hoists a label to the head
-- of a row; the occurs checks; and the side condition in 'unifyRow' that
-- stops one tail variable being bound twice.
module Compiler.Typecheck.Unify
  ( unify,
    unifyRow,
    rewriteRow,
    rowTail,
    occursType,
    occursRow,
  )
where

import Compiler.Typecheck.Types
import Compiler.Types (Effect, Span, TyName)
import Data.Map qualified as M

-- | Make two types equal, recording what that took in the substitution.
unify :: Span -> Type -> Type -> Infer ()
unify ann left right = do
  left' <- zonkType left
  right' <- zonkType right
  go left' right'
  where
    go (TypeVar a) (TypeVar b) | a == b = pure ()
    go (TypeVar a) ty = bindType ann a ty
    go ty (TypeVar a) = bindType ann a ty
    -- Two names are the same type only when they are the same name. That is
    -- what stops a type that mentions itself from unfolding for ever, and it
    -- makes two unrelated names fail at once rather than by walking.
    go (TypeNamed a) (TypeNamed b)
      | a == b = pure ()
      | otherwise = throwType (TypeMismatch ann (TypeNamed a) (TypeNamed b))
    -- A name against a shape: look under the name. The shape is finite, so
    -- each step of this uses one up.
    go (TypeNamed a) ty = withUnfolded ann a (\a' -> unify ann a' ty)
    go ty (TypeNamed a) = withUnfolded ann a (unify ann ty)
    go TypeInt TypeInt = pure ()
    go TypeBool TypeBool = pure ()
    go TypeString TypeString = pure ()
    -- Closed variants, so the cases have to match exactly.
    go (TypeVariant left') (TypeVariant right')
      | map fst left' == map fst right' =
          mapM_ (uncurry (unify ann)) (zip (map snd left') (map snd right'))
    -- Closed records, so the labels have to match exactly.
    go (TypeRecord left') (TypeRecord right')
      | map fst left' == map fst right' =
          mapM_ (uncurry (unify ann)) (zip (map snd left') (map snd right'))
    go TypeUnit TypeUnit = pure ()
    go (TypeFun fromA rowA toA) (TypeFun fromB rowB toB) = do
      unify ann fromA fromB
      unifyRow ann rowA rowB
      toA' <- zonkType toA
      toB' <- zonkType toB
      unify ann toA' toB'
    go a b = throwType (TypeMismatch ann a b)

-- | Do something with what a name stands for.
withUnfolded :: Span -> TyName -> (Type -> Infer ()) -> Infer ()
withUnfolded ann name use = do
  found <- unfold name
  case found of
    Just shape -> use shape
    Nothing -> throwType (UnknownType ann name)

bindType :: Span -> TypeVarId -> Type -> Infer ()
bindType ann var ty
  | TypeVar other <- ty, other == var = pure ()
  | occursType var ty = throwType (OccursCheck ann var ty)
  | otherwise = extendSubst (singleType var ty)

-- | Make two rows equal.
--
-- The interesting case is a row whose head is a concrete label meeting a row
-- that does not obviously have it. 'rewriteRow' hoists the label out, growing
-- an open tail if that is what it takes.
unifyRow :: Span -> Row -> Row -> Infer ()
unifyRow ann left right = do
  left' <- zonkRow left
  right' <- zonkRow right
  go left' right'
  where
    go RowEmpty RowEmpty = pure ()
    go (RowVar a) (RowVar b) | a == b = pure ()
    go (RowVar a) row = bindRow ann a row
    go row (RowVar a) = bindRow ann a row
    go (RowExtend label rest) row = do
      residual <- rewriteRow ann label row
      -- The side condition. If the left tail is already solved, carrying on
      -- would bind it a second time and the walk would not stop.
      subst <- currentSubst
      case rowTail rest of
        Just tailVar
          | M.member tailVar (substRows subst) ->
              throwType (RecursiveRow ann (RowExtend label rest) row)
        _ -> pure ()
      rest' <- zonkRow rest
      residual' <- zonkRow residual
      unifyRow ann rest' residual'
    go a b = throwType (RowMismatch ann a b)

bindRow :: Span -> RowVarId -> Row -> Infer ()
bindRow ann var row
  | RowVar other <- row, other == var = pure ()
  | occursRow var row = throwType (RowOccursCheck ann var row)
  | otherwise = extendSubst (singleRow var row)

-- | Produce a row equal to the input whose head is the label, and return what
-- is left under it.
--
-- A closed row cannot grow, so a missing label is an error. An open tail can
-- grow: bind it to @<label | fresh>@ and hand back the fresh tail. That one
-- rewrite is what lets two computations with different effects sequence.
rewriteRow :: Span -> Effect -> Row -> Infer Row
rewriteRow ann label row = do
  row' <- zonkRow row
  go row'
  where
    go RowEmpty = throwType (MissingLabel ann label RowEmpty)
    go (RowExtend found rest)
      | found == label = pure rest
      | otherwise = RowExtend found <$> go rest
    go (RowVar var) = do
      fresh <- freshRowVar
      extendSubst (singleRow var (RowExtend label (RowVar fresh)))
      pure (RowVar fresh)

-- | The variable a row ends in, if it is open.
rowTail :: Row -> Maybe RowVarId
rowTail RowEmpty = Nothing
rowTail (RowVar var) = Just var
rowTail (RowExtend _ rest) = rowTail rest

occursType :: TypeVarId -> Type -> Bool
occursType var = go
  where
    go (TypeVar other) = other == var
    go TypeInt = False
    go TypeBool = False
    go TypeString = False
    go (TypeNamed _) = False
    go (TypeRecord fields) = any (go . snd) fields
    go (TypeVariant cases) = any (go . snd) cases
    go TypeUnit = False
    go (TypeFun from _ to) = go from || go to

occursRow :: RowVarId -> Row -> Bool
occursRow var = go
  where
    go RowEmpty = False
    go (RowVar other) = other == var
    go (RowExtend _ rest) = go rest
