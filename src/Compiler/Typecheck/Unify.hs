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
import Compiler.Types (Effect, Label, Span, TyName, sortFields)
import Control.Monad (zipWithM_)
import Data.Map qualified as M

-- | Make two types equal, recording what that took in the substitution.
unify :: Span -> Type -> Type -> Infer ()
unify ann left right = do
  left' <- zonkType left
  right' <- zonkType right
  go left' right'
  where
    go (TypeVar a) (TypeVar b) | a == b = pure ()
    -- A whole-number literal's variable is an int or an Int64, and any
    -- other type is refused at once, as if the literal were an int.
    go (TypeVar a) ty = bindVar ann a ty (go TypeInt ty)
    go ty (TypeVar a) = bindVar ann a ty (go ty TypeInt)
    -- A rigid variable is only ever itself. Every other pairing falls to the
    -- mismatch at the end.
    go (TypeRigid _ a) (TypeRigid _ b) | a == b = pure ()
    -- @f<a>@ against anything applied to as many arguments: the heads
    -- unify, then the arguments. A name keeps its first arguments in its
    -- head, so @f<a>@ against @Result<String, Int>@ is @f := Result<String>@
    -- and @a := Int@. That is Haskell's rule: a class's variable stands for
    -- a type with its last parameters left off.
    go (TypeApply f as) ty = applied ann f as ty (TypeMismatch ann (TypeApply f as) ty)
    go ty (TypeApply f as) = applied ann f as ty (TypeMismatch ann ty (TypeApply f as))
    -- Two names are the same type only when they are the same name. That is
    -- what stops a type that mentions itself from unfolding for ever, and it
    -- makes two unrelated names fail at once rather than by walking.
    --
    -- A name that only renames another name, @type ints = list<int>@, is
    -- that name, so it is looked under before two names are called
    -- different. resolve refuses an alias that stands for itself, so the
    -- renaming always ends.
    go (TypeNamed a as) (TypeNamed b bs)
      | a == b, length as == length bs = zipWithM_ (unify ann) as bs
      | otherwise = do
          underA <- renaming a as
          underB <- renaming b bs
          case (underA, underB) of
            (Just a', _) -> unify ann a' (TypeNamed b bs)
            (_, Just b') -> unify ann (TypeNamed a as) b'
            _ -> throwType (TypeMismatch ann (TypeNamed a as) (TypeNamed b bs))
    -- A name against a shape: look under the name, with its arguments put
    -- in. The shape is finite, so each step of this uses one up.
    --
    --
    -- A declared record or variant is nominal, so a closed shape is not one
    -- of it: @{ x: 1, y: 2 }@ is not a @Coord@, and @Coord { x: 1, y: 2 }@
    -- is. An open shape becomes the name, so @\r -> r.x@ takes a @Coord@.
    -- A name that only renames another looks under itself first.
    go (TypeNamed a as) ty = withUnfolded ann a as (\a' -> meetsName ann a as a' ty (unify ann a' ty))
    go ty (TypeNamed a as) = withUnfolded ann a as (\a' -> meetsName ann a as a' ty (unify ann ty a'))
    go TypeInt TypeInt = pure ()
    go TypeBool TypeBool = pure ()
    go TypeString TypeString = pure ()
    go TypeChar TypeChar = pure ()
    go TypeFloat TypeFloat = pure ()
    go TypeInt64 TypeInt64 = pure ()
    go (TypeVariant leftCases leftTail) (TypeVariant rightCases rightTail) =
      unifyRowed ann TypeVariant (leftCases, leftTail) (rightCases, rightTail)
    go (TypeRecord leftFields leftTail) (TypeRecord rightFields rightTail) =
      unifyRowed ann TypeRecord (leftFields, leftTail) (rightFields, rightTail)
    go TypeUnit TypeUnit = pure ()
    go (TypeArray a) (TypeArray b) = unify ann a b
    -- A function takes all its parameters at once, so two functions of a
    -- different number of them are different types.
    go (TypeFun fromA rowA toA) (TypeFun fromB rowB toB)
      | length fromA /= length fromB = throwType (TypeMismatch ann (TypeFun fromA rowA toA) (TypeFun fromB rowB toB))
      | otherwise = do
          mapM_ (\(a, b) -> do a' <- zonkType a; b' <- zonkType b; unify ann a' b') (zip fromA fromB)
          unifyRow ann rowA rowB
          toA' <- zonkType toA
          toB' <- zonkType toB
          unify ann toA' toB'
    -- A hidden row of a name: the effects of one of its arrows.
    go (TypeRow a) (TypeRow b) = unifyRow ann a b
    go a b = throwType (TypeMismatch ann a b)

-- | A variable applied to arguments meets another type.
--
-- A name that only renames another is looked under when it has too few
-- arguments of its own.
applied :: Span -> Type -> [Type] -> Type -> TypeError -> Infer ()
applied ann f as ty mismatch = case splitApplied (length as) ty of
  Just (held, bs) -> do
    unify ann f held
    zipWithM_ (unify ann) as bs
  Nothing -> case ty of
    TypeNamed name args -> do
      under <- renaming name args
      maybe (throwType mismatch) (\ty' -> applied ann f as ty' mismatch) under
    _ -> throwType mismatch

-- | A name meets a shape. The name stands for @under@, with its arguments
-- in.
--
-- A declared record or variant meets a closed shape, which is not it.
--
-- It meets an open shape, which becomes it. Each label in front has to be
-- one the name has, and holds what the name says. Then the tail is solved
-- to the name itself, and 'applyType' reads a record whose tail is a name
-- as that name. Solving the tail to the rest of the fields would make a
-- closed shape instead, and the next time it met the name it would be
-- refused.
--
-- Anything else, an alias of a scalar or an array, is what it stands for,
-- and the last argument unifies the two in the order they were written, so
-- a message says them that way round.
meetsName :: Span -> TyName -> [Type] -> Type -> Type -> Infer () -> Infer ()
meetsName ann name args under shape asWritten = case (under, shape) of
  (TypeRecord {}, TypeRecord _ Nothing) -> refuse
  (TypeVariant {}, TypeVariant _ Nothing) -> refuse
  (TypeRecord fields Nothing, TypeRecord front (Just tailVar)) ->
    onto fields front tailVar (\label -> NoSuchField ann label named)
  (TypeVariant cases Nothing, TypeVariant front (Just tailVar)) ->
    onto cases front tailVar (const (TypeMismatch ann named shape))
  _ -> asWritten
  where
    named = TypeNamed name args
    refuse = throwType (ShapeIsNotNamed ann named shape)
    onto declared front tailVar missing = do
      sequence_
        [ maybe (throwType (missing label)) (\held -> unify ann held ty) (lookup label declared)
        | (label, ty) <- front
        ]
      bindType ann tailVar named

-- | What a name stands for, when that is only another name.
renaming :: TyName -> [Type] -> Infer (Maybe Type)
renaming name args = do
  found <- unfold name args
  pure $ case found of
    Just named@(TypeNamed {}) -> Just named
    _ -> Nothing

-- | Do something with what a name stands for.
withUnfolded :: Span -> TyName -> [Type] -> (Type -> Infer ()) -> Infer ()
withUnfolded ann name args use = do
  found <- unfold name args
  case found of
    Just shape -> use shape
    Nothing -> throwType (UnknownType ann name)

-- | Bind a variable. One that can only be an int or an Int64 passes that on
-- to a variable, and refuses any other type with @asInt@, the error an int
-- would give.
bindVar :: Span -> TypeVarId -> Type -> Infer () -> Infer ()
bindVar ann var ty asInt = do
  integral <- isIntegralVar var
  if not integral
    then bindType ann var ty
    else case ty of
      TypeVar other -> markIntegral other >> bindType ann var ty
      TypeInt64 -> bindType ann var ty
      _ -> do
        wide <- trying (unify ann TypeInt64 ty)
        -- Refused, it is an int, so what reports the error names one.
        if wide then bindType ann var ty else bindType ann var TypeInt >> asInt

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
    go (RowExtend label args rest) row = do
      let shared = rowTail rest == rowTail row
      residual <- rewriteRow ann label args row
      -- The side condition. If the rewrite grew the tail both rows share,
      -- carrying on would bind it a second time and the walk would not
      -- stop. A tail solved by unifying the label's arguments is not that:
      -- they can hold the tail, as a hidden row of a name does.
      subst <- currentSubst
      case rowTail rest of
        Just tailVar
          | shared,
            M.member tailVar (substRows subst) ->
              throwType (RecursiveRow ann (RowExtend label args rest) row)
        _ -> pure ()
      rest' <- zonkRow rest
      residual' <- zonkRow residual
      unifyRow ann rest' residual'
    go a b = throwType (RowMismatch ann a b)

-- | Make two records equal, or two variants. One rule serves both, because
-- both keep unique labels and differ only in what a label means.
--
-- A label both have unifies what it holds. A label only one has must be
-- absorbed by the other's open tail, and a closed one has no tail to absorb
-- it with. Two open ones each grow to take what the other has and share one
-- fresh tail, so that later growth reaches both.
--
-- This is not the scoped-label rule the effect row uses. A row keeps
-- duplicate labels on purpose; a record and a variant cannot have two.
unifyRowed ::
  Span ->
  ([(Label, Type)] -> Maybe TypeVarId -> Type) ->
  ([(Label, Type)], Maybe TypeVarId) ->
  ([(Label, Type)], Maybe TypeVarId) ->
  Infer ()
unifyRowed ann build (leftLabels, leftTail) (rightLabels, rightTail) = do
  sequence_
    [ unify ann leftType rightType
    | (label, leftType) <- leftLabels,
      Just rightType <- [lookup label rightLabels]
    ]
  case (leftTail, rightTail) of
    (Nothing, Nothing)
      | null onlyLeft, null onlyRight -> pure ()
      | otherwise -> mismatch
    -- The left is closed, so the right may not have a label it lacks, and
    -- the right's tail takes what the left has over.
    (Nothing, Just var)
      | null onlyRight -> bindRowed ann build var onlyLeft Nothing
      | otherwise -> mismatch
    (Just var, Nothing)
      | null onlyLeft -> bindRowed ann build var onlyRight Nothing
      | otherwise -> mismatch
    (Just leftVar, Just rightVar)
      -- One tail cannot grow two different ways at once.
      | leftVar == rightVar ->
          if null onlyLeft && null onlyRight then pure () else mismatch
      | otherwise -> do
          shared <- freshTypeVar
          bindRowed ann build leftVar onlyRight (Just shared)
          bindRowed ann build rightVar onlyLeft (Just shared)
  where
    onlyLeft = [one | one@(label, _) <- leftLabels, label `notElem` map fst rightLabels]
    onlyRight = [one | one@(label, _) <- rightLabels, label `notElem` map fst leftLabels]
    mismatch =
      throwType
        (TypeMismatch ann (build leftLabels leftTail) (build rightLabels rightTail))

-- | Solve a tail to the labels it was missing, plus a new tail.
bindRowed ::
  Span ->
  ([(Label, Type)] -> Maybe TypeVarId -> Type) ->
  TypeVarId ->
  [(Label, Type)] ->
  Maybe TypeVarId ->
  Infer ()
bindRowed ann build var labels tailVar
  | any (occursType var . snd) labels =
      throwType (OccursCheck ann var (build labels tailVar))
  | otherwise = extendSubst (singleType var (build (sortFields labels) tailVar))

bindRow :: Span -> RowVarId -> Row -> Infer ()
bindRow ann var row
  | RowVar other <- row, other == var = pure ()
  | occursRow var row = throwType (RowOccursCheck ann var row)
  | otherwise = extendSubst (singleRow var row)

-- | Produce a row equal to the input whose head is the label, and return what
-- is left under it.
--
-- A closed row cannot grow, so a missing label is an error. An open tail can
-- grow: bind it to @<label args | fresh>@ and hand back the fresh tail. That
-- one rewrite is what lets two computations with different effects sequence.
--
-- Matching is by label, and the arguments are unified where the label is
-- found. So @error<string>@ against @error<int>@ fails on the argument and
-- not on the label, the same way a record field of the same name does.
rewriteRow :: Span -> Effect -> [Type] -> Row -> Infer Row
rewriteRow ann label args row = do
  row' <- zonkRow row
  go row'
  where
    go RowEmpty = throwType (MissingLabel ann label RowEmpty)
    go (RowExtend found foundArgs rest)
      | found == label = do
          zipWithM_ (unify ann) args foundArgs
          pure rest
      | otherwise = RowExtend found foundArgs <$> go rest
    go (RowVar var) = do
      fresh <- freshRowVar
      extendSubst (singleRow var (RowExtend label args (RowVar fresh)))
      pure (RowVar fresh)

-- | The variable a row ends in, if it is open.
rowTail :: Row -> Maybe RowVarId
rowTail RowEmpty = Nothing
rowTail (RowVar var) = Just var
rowTail (RowExtend _ _ rest) = rowTail rest

occursType :: TypeVarId -> Type -> Bool
occursType var = go
  where
    go (TypeVar other) = other == var
    go TypeRigid {} = False
    go TypeInt = False
    go TypeBool = False
    go TypeString = False
    go TypeChar = False
    go TypeFloat = False
    go TypeInt64 = False
    -- An argument may hold the variable, so @a := list<a>@ is caught here
    -- the way it is inside a record.
    go (TypeNamed _ args) = any go args
    go (TypeApply held args) = go held || any go args
    go (TypeArray held) = go held
    go (TypeRecord fields tailVar) = any (go . snd) fields || tailVar == Just var
    -- A tail is a variable too, so an infinite variant is caught here.
    go (TypeVariant cases tailVar) = any (go . snd) cases || tailVar == Just var
    go TypeUnit = False
    -- A row carries the arguments of every label it has, so a variable can
    -- hide in one. @a := unit -{error<a>}-> unit@ is caught here.
    go (TypeFun from row to) = any go from || goRow row || go to
    go (TypeRow row) = goRow row
    goRow RowEmpty = False
    goRow (RowVar _) = False
    goRow (RowExtend _ args rest) = any go args || goRow rest

occursRow :: RowVarId -> Row -> Bool
occursRow var = go
  where
    go RowEmpty = False
    go (RowVar other) = other == var
    -- A label's arguments can hold a row too: the effects of a function,
    -- or a hidden row of a name. @e := <tasks<{e}>>@ is as infinite as
    -- @e := <tasks | e>@.
    go (RowExtend _ args rest) = any inType args || go rest
    inType = \case
      TypeFun from row to -> any inType from || go row || inType to
      TypeRow row -> go row
      TypeNamed _ args -> any inType args
      TypeApply held args -> inType held || any inType args
      TypeArray held -> inType held
      TypeRecord fields _ -> any (inType . snd) fields
      TypeVariant cases _ -> any (inType . snd) cases
      _ -> False
