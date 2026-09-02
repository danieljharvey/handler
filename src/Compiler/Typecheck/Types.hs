-- | The types the typechecker works in, and the monad it runs in.
--
-- These are not the surface types from "Compiler.Types". A signature says
-- @int -> unit@; inference needs an arrow that also carries an effect row,
-- plus variables it can solve for. 'Compiler.Typecheck.fromSurface' converts
-- one into the other.
module Compiler.Typecheck.Types
  ( -- * types and rows
    Type (..),
    Row (..),
    TypeVarId (..),
    RowVarId (..),
    Scheme (..),

    -- * substitution
    Subst (..),
    applyType,
    applyRow,
    applyScheme,
    singleType,
    singleRow,

    -- * errors
    TypeError (..),

    -- * the monad
    Infer,
    InferState (..),
    runInfer,
    throwType,
    freshType,
    freshRow,
    freshTypeVar,
    freshRowVar,
    currentSubst,
    declaredType,
    fromSurface,
    unfold,
    extendSubst,
    zonkType,
    zonkRow,
  )
where

import Compiler.Types
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State.Strict (State, evalState, gets, modify')
import Data.Map qualified as M

-------------------------------------------------------------------------------
-- types and rows
-------------------------------------------------------------------------------

-- | A variable the solver can fill in with a type.
newtype TypeVarId = TypeVarId Int
  deriving newtype (Eq, Ord, Show)

-- | A variable the solver can fill in with a row. Kept apart from
-- 'TypeVarId' so unification cannot confuse the two.
newtype RowVarId = RowVarId Int
  deriving newtype (Eq, Ord, Show)

data Type
  = TypeVar TypeVarId
  | TypeInt
  | TypeBool
  | TypeString
  | -- | A closed record. The fields are kept in label order, so two records
    -- with the same fields are the same type however they were written.
    TypeRecord [(Label, Type)]
  | -- | A closed variant. Cases in label order, for the same reason.
    TypeVariant [(Label, Type)]
  | -- | A declared type, by name. Two names are the same type only when they
    -- are the same name, which is what makes a type that mentions itself
    -- terminate: the comparison stops at the name.
    TypeNamed TyName
  | TypeUnit
  | -- | @a -{row}-> b@. The row is what one application may perform, not
    -- what evaluating the function value performs. A lambda value is pure.
    TypeFun Type Row Type
  deriving (Eq, Ord, Show)

-- | A scoped-label row. Duplicates are meaningful: @<read, read | r>@ is not
-- @<read | r>@. That is what lets an inner handler forward to an outer one.
--
-- Labels carry no payload, so this is the record row from the row-polymorphic
-- calculus with the field type removed.
data Row
  = RowEmpty
  | RowVar RowVarId
  | RowExtend Effect Row
  deriving (Eq, Ord, Show)

-- | Generalise over both namespaces. Only literals, variables and lambdas are
-- eligible, which is the syntactic value restriction.
data Scheme = Scheme
  { schemeTypeVars :: [TypeVarId],
    schemeRowVars :: [RowVarId],
    schemeType :: Type
  }
  deriving (Eq, Ord, Show)

-------------------------------------------------------------------------------
-- substitution
-------------------------------------------------------------------------------

data Subst = Subst
  { substTypes :: M.Map TypeVarId Type,
    substRows :: M.Map RowVarId Row
  }
  deriving (Eq, Ord, Show)

-- | @a <> b@ applies @b@ first, then @a@.
instance Semigroup Subst where
  a <> b =
    Subst
      { substTypes =
          M.union (M.map (applyType a) (substTypes b)) (substTypes a),
        substRows =
          M.union (M.map (applyRow a) (substRows b)) (substRows a)
      }

instance Monoid Subst where
  mempty = Subst mempty mempty

singleType :: TypeVarId -> Type -> Subst
singleType var ty = Subst (M.singleton var ty) mempty

singleRow :: RowVarId -> Row -> Subst
singleRow var row = Subst mempty (M.singleton var row)

applyType :: Subst -> Type -> Type
applyType subst = go
  where
    go (TypeVar var) = maybe (TypeVar var) (applyType subst) (M.lookup var (substTypes subst))
    go TypeInt = TypeInt
    go TypeBool = TypeBool
    go TypeString = TypeString
    go (TypeRecord fields) = TypeRecord [(name, go ty) | (name, ty) <- fields]
    go (TypeVariant cases) = TypeVariant [(name, go ty) | (name, ty) <- cases]
    go (TypeNamed name) = TypeNamed name
    go TypeUnit = TypeUnit
    go (TypeFun from row to) = TypeFun (go from) (applyRow subst row) (go to)

applyRow :: Subst -> Row -> Row
applyRow subst = go
  where
    go RowEmpty = RowEmpty
    go (RowVar var) = maybe (RowVar var) (applyRow subst) (M.lookup var (substRows subst))
    go (RowExtend label rest) = RowExtend label (go rest)

-- | A quantified variable is not free, so the substitution must not reach it.
applyScheme :: Subst -> Scheme -> Scheme
applyScheme subst scheme =
  scheme {schemeType = applyType narrowed (schemeType scheme)}
  where
    narrowed =
      Subst
        { substTypes = foldr M.delete (substTypes subst) (schemeTypeVars scheme),
          substRows = foldr M.delete (substRows subst) (schemeRowVars scheme)
        }

-------------------------------------------------------------------------------
-- errors
-------------------------------------------------------------------------------

-- | Every error carries the span of the node that raised it, so a message can
-- point at the input the way 'Parser.renderParseError' does.
data TypeError
  = TypeMismatch Span Type Type
  | RowMismatch Span Row Row
  | OccursCheck Span TypeVarId Type
  | RowOccursCheck Span RowVarId Row
  | -- | A closed row cannot grow, so the label can never appear.
    MissingLabel Span Effect Row
  | -- | Unifying these rows would bind one tail twice.
    RecursiveRow Span Row Row
  | UnboundVariable Span Identifier
  | -- | The record has no such field. Records are closed, so this is known.
    NoSuchField Span Label Type
  | -- | The thing before the dot is not a record.
    NotARecord Span Label Type
  | -- | The thing being matched is not a variant.
    NotAVariant Span Type
  | -- | @==@ compares two scalars, and it has to know which where it is
    -- written. A record, a variant, a function and a type still unknown are
    -- all rejected here.
    NotComparable Span Type
  | -- | The parser's resolve pass rejects this already.
    UnknownCase Span Label
  | UnknownType Span TyName
  | -- | The parser's resolve pass rejects this already, so it should not
    -- arise. The case keeps the lookup total.
    UnknownOperation Span Operation
  | -- | An effect at the entry point must be monomorphic, because the host
    -- cannot make a value of unknown type.
    PolymorphicBoundaryEffect Span Effect
  deriving (Eq, Ord, Show)

-------------------------------------------------------------------------------
-- the monad
-------------------------------------------------------------------------------

data InferState = InferState
  { -- | One counter for both namespaces. The ids never meet.
    isNextVar :: Int,
    isSubst :: Subst,
    -- | What each declared name stands for. Read only: unification needs it
    -- to see under a name.
    isTypes :: TypeTable
  }

newtype Infer a = Infer (ExceptT TypeError (State InferState) a)
  deriving newtype (Functor, Applicative, Monad)

runInfer :: TypeTable -> Infer a -> Either TypeError a
runInfer table (Infer action) =
  evalState (runExceptT action) (InferState 0 mempty table)

-- | What a name stands for, as a surface type.
declaredType :: TyName -> Infer (Maybe Ty)
declaredType name = Infer (gets (M.lookup name . isTypes))

throwType :: TypeError -> Infer a
throwType = Infer . throwError

nextVar :: Infer Int
nextVar = Infer $ do
  n <- gets isNextVar
  modify' (\state -> state {isNextVar = n + 1})
  pure n

freshTypeVar :: Infer TypeVarId
freshTypeVar = TypeVarId <$> nextVar

freshRowVar :: Infer RowVarId
freshRowVar = RowVarId <$> nextVar

freshType :: Infer Type
freshType = TypeVar <$> freshTypeVar

-- | Give a pure term a fresh open tail, never 'RowEmpty'.
--
-- Two closed rows cannot merge, so @<io>@ would fail to unify with
-- @<writer>@ and sequencing two effects would break. Close the leftover tails
-- once, at the top level.
freshRow :: Infer Row
freshRow = RowVar <$> freshRowVar

currentSubst :: Infer Subst
currentSubst = Infer (gets isSubst)

extendSubst :: Subst -> Infer ()
extendSubst new =
  Infer (modify' (\state -> state {isSubst = new <> isSubst state}))

-- | Turn a signature into an inference type.
--
-- A signature carries no effect annotation, so an arrow inside one gets a
-- fresh open row. A declared name stays a name: unfolding it here would not
-- stop for a type that mentions itself.
fromSurface :: M.Map TyVar Type -> Ty -> Infer Type
fromSurface assign = \case
  TInt -> pure TypeInt
  TBool -> pure TypeBool
  TString -> pure TypeString
  TRecord fields ->
    TypeRecord . sortFields
      <$> traverse (\(name, ty) -> (,) name <$> fromSurface assign ty) fields
  TVariant cases ->
    TypeVariant . sortFields
      <$> traverse (\(name, ty) -> (,) name <$> fromSurface assign ty) cases
  TNamed name -> pure (TypeNamed name)
  TUnit -> pure TypeUnit
  TVar name -> maybe freshType pure (M.lookup name assign)
  TFun from to ->
    TypeFun <$> fromSurface assign from <*> freshRow <*> fromSurface assign to

-- | What a name stands for, as an inference type.
unfold :: TyName -> Infer (Maybe Type)
unfold name = declaredType name >>= traverse (fromSurface mempty)

-- | Apply everything solved so far.
zonkType :: Type -> Infer Type
zonkType ty = flip applyType ty <$> currentSubst

zonkRow :: Row -> Infer Row
zonkRow row = flip applyRow row <$> currentSubst
