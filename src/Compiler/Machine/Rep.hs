-- | What a value is at runtime, as far as its type says.
--
-- Code generation asks this about every local. A scalar can live as a plain
-- number; everything else is a reference. A type still a variable says
-- nothing, so a value of it has to be in the one form every type shares.
module Compiler.Machine.Rep
  ( Rep (..),
    repOf,
    fieldType,
    caseType,
    recordLabels,
  )
where

import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Label, Ty (..), TyVar, TypeTable, expand)
import Data.List (sort)
import Data.Map qualified as M

data Rep
  = RInt
  | RBool
  | RUnit
  | RString
  | -- | A float: a plain f64 where the type is known, and a box elsewhere.
    RFloat
  | -- | An Int64: a plain i64 where the type is known, and a box elsewhere.
    RInt64
  | -- | A record, a variant, an array or a function.
    RRef
  | -- | A type variable: any of the above.
    RAny
  deriving (Eq, Ord, Show)

-- | A declared name stands for its body, with its arguments put in. The
-- arguments are inference types and the body is a surface type, so a
-- parameter in the body is looked up rather than substituted.
repOf :: TypeTable -> Type -> Rep
repOf table = \case
  TypeVar _ -> RAny
  TypeRigid {} -> RAny
  -- A hidden row is never a value.
  TypeRow _ -> RAny
  -- What the head stands for is not known here, so it is held the way a
  -- variable is.
  TypeApply {} -> RAny
  TypeInt -> RInt
  TypeBool -> RBool
  TypeString -> RString
  TypeChar -> RInt
  TypeFloat -> RFloat
  TypeInt64 -> RInt64
  TypeUnit -> RUnit
  TypeRecord {} -> RRef
  TypeVariant {} -> RRef
  TypeFun {} -> RRef
  TypeArray _ -> RRef
  TypeNamed name args -> case M.lookup name table of
    Nothing -> RAny
    Just (params, body) -> surfaceRep table (M.fromList (zip params args)) body

surfaceRep :: TypeTable -> M.Map TyVar Type -> Ty -> Rep
surfaceRep table assign = \case
  TConstrained inner _ -> surfaceRep table assign inner
  TVar var -> maybe RAny (repOf table) (M.lookup var assign)
  -- No declared type's body applies a variable; resolve refuses one.
  TApply {} -> RAny
  TInt -> RInt
  TBool -> RBool
  TString -> RString
  TChar -> RInt
  TFloat -> RFloat
  TInt64 -> RInt64
  TUnit -> RUnit
  TRecord _ -> RRef
  TVariant _ -> RRef
  TFun _ _ -> RRef
  TArray _ -> RRef
  -- A name inside a body has surface arguments, which can mention the outer
  -- parameters. Expanding it puts those in, and the outer ones stay for the
  -- assignment to answer.
  TNamed name args -> maybe RAny (surfaceRep table assign) (expand table name args)

-- | The type of one field, as a representation, when the record's type says.
fieldType :: TypeTable -> Type -> Label -> Maybe Rep
fieldType table ty label = case ty of
  TypeRecord fields _ -> repOf table <$> lookup label fields
  TypeNamed name args -> do
    (params, body) <- M.lookup name table
    inSurface (M.fromList (zip params args)) body
  _ -> Nothing
  where
    inSurface assign = \case
      TRecord fields -> surfaceRep table assign <$> lookup label fields
      TNamed name args -> expand table name args >>= inSurface assign
      TVar var -> M.lookup var assign >>= \inner -> fieldType table inner label
      _ -> Nothing

-- | What one case carries, as a representation, when the variant's type says.
caseType :: TypeTable -> Type -> Label -> Maybe Rep
caseType table ty label = case ty of
  TypeVariant cases _ -> repOf table <$> lookup label cases
  TypeNamed name args -> do
    (params, body) <- M.lookup name table
    inSurface (M.fromList (zip params args)) body
  _ -> Nothing
  where
    inSurface assign = \case
      TVariant cases -> surfaceRep table assign <$> lookup label cases
      TNamed name args -> expand table name args >>= inSurface assign
      TVar var -> M.lookup var assign >>= \inner -> caseType table inner label
      _ -> Nothing

-- | The labels of a closed record, in the order its fields are held.
--
-- A record value always holds its fields in label order, so a closed type
-- says where each one is. An open record type does not say what else the
-- value holds, so it says nothing here.
recordLabels :: TypeTable -> Type -> Maybe [Label]
recordLabels table = \case
  TypeRecord fields Nothing -> Just (map fst fields)
  TypeNamed name args -> do
    (params, body) <- M.lookup name table
    inSurface (M.fromList (zip params args)) body
  _ -> Nothing
  where
    inSurface assign = \case
      TRecord fields -> Just (sort (map fst fields))
      TNamed name args -> expand table name args >>= inSurface assign
      TVar var -> M.lookup var assign >>= recordLabels table
      _ -> Nothing
