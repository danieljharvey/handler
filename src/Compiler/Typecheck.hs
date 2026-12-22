{-# LANGUAGE OverloadedStrings #-}

-- | Hindley-Milner inference with an effect row on every arrow.
--
-- The row half follows Leijen's scoped labels. A row carries effect
-- __labels__, never operation names, so a row is the record row with the
-- field type removed. "Compiler.Typecheck.Unify" holds that machinery.
--
-- Two rules keep the rest honest. Every pure term gets a fresh open row tail,
-- never 'RowEmpty', or two effects cannot be sequenced. The tails are closed
-- to empty once, at the top level, and the labels left over are the effects
-- the program does not handle. That set is the import list for phase 6.
module Compiler.Typecheck
  ( typecheck,
    typecheckTyped,
    typecheckCached,
    typecheckCachedWith,
    Imported (..),
    checkedOnly,
    typecheckOpen,
    typecheckOpenCached,
    TypeCache,
    emptyTypeCache,
    unionTypeCache,
    typeCacheKeys,
    typecheckEveryUnit,
    typecheckEveryUnitWith,
    TypedUnit (..),
    renderTypeAlone,
    renderSchemeAlone,
    renderSchemeWith,
    CacheStats (..),
    toSurface,
    stepParts,
    renderTypeError,
    typeErrorMessage,
    typeErrorSpan,
  )
where

import Compiler.Machine.Rep (Rep (..), repOf)
import Compiler.Report (Colour (Plain), reportAt)
import Compiler.Typecheck.Types
import Compiler.Typecheck.Unify (occursRow, rewriteRow, rowTail, unify, unifyRow)
import Compiler.Types
import Compiler.Unit
  ( Ref (..),
    Unit (..),
    UnitBody (..),
    UnitHash,
    UnitId (..),
    Units (..),
    encodeBody,
    encodeRef,
    hashBuilder,
    hashBytes,
    hashText,
    renameBinding,
    renameExpr,
    renderHash,
    shiftMadeUp,
    splitUnits,
    splitUnitsWith,
    unitDefines,
    unitHashes,
  )
import Control.Monad (foldM, foldM_, replicateM, unless, when, zipWithM)
import Data.Bifunctor qualified as Bifunctor
import Data.ByteString.Builder qualified as B
import Data.Foldable (foldrM, for_, traverse_)
import Data.List (intercalate, nub, nubBy, sortOn, uncons)
import Data.Map qualified as M
import Data.Maybe (isJust, listToMaybe, maybeToList)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Traversable (for)

-------------------------------------------------------------------------------
-- environments
-------------------------------------------------------------------------------

-- | What a variable stands for. A lambda parameter holds a 'mono' scheme, a
-- let binding of a value holds a generalised one.
type TypeEnv = M.Map Identifier Scheme

-- | The signature of one operation, and the effect that declares it.
data OpInfo = OpInfo
  { oiEffect :: Effect,
    -- | The parameters of the effect this operation belongs to. They become
    -- the arguments the row carries beside the label.
    oiParams :: [TyVar],
    oiParam :: Ty,
    oiResult :: Ty
  }

-- | Operation names are unique across all effects, so one map serves.
type OpEnv = M.Map Operation OpInfo

-- | One case of a variant: what it carries, and the whole variant it belongs
-- to. Case names are unique across all variants, for the same reason
-- operation names are.
-- | A case name, and what it takes to build the variant it belongs to.
type CaseEnv = M.Map Label CaseInfo

-- | The declaration a case belongs to.
--
-- The parameters are here because one assignment has to serve the payload
-- and every case together. Reading them separately would give the @a@ of
-- @Some : a@ a different variable from the @a@ of another case.
--
-- The name is the type a case builds and a match takes. A case names its
-- variant, so the name is known where the case is written, and a type
-- keeps its name from the start.
data CaseInfo = CaseInfo
  { caseOwner :: TyName,
    caseParams :: [TyVar],
    casePayload :: Ty,
    caseSiblings :: [(Label, Ty)]
  }

-- | Everything the declarations say. Passed around as one thing, because
-- every rule that needs one of these may need the other.
data Decls = Decls
  { declOps :: OpEnv,
    declCases :: CaseEnv,
    declRecords :: RecordEnv,
    -- | Every method, by name: its class, the class's parameter, and its
    -- type.
    declMethods :: M.Map Identifier (TyName, TyVar, Ty),
    -- | Each method's binding in every instance, by the type it is for.
    declInstances :: M.Map Identifier (M.Map Text Identifier),
    -- | Each class's dictionary in every instance, by the type it is for.
    declDictionaries :: M.Map TyName (M.Map Text Identifier),
    -- | Each class's parameter and its methods, which say what its
    -- dictionary holds.
    declClasses :: M.Map TyName (TyVar, [(Identifier, Ty)], [TyName]),
    -- | What each instance needs, by its class and the type it is for: the
    -- type's variables, and the class each of those needs.
    declContexts :: M.Map (TyName, Text) ([TyVar], [(TyName, TyVar)]),
    -- | Every instance's bindings: its methods and its dictionary.
    declInstanceBindings :: [Identifier],
    -- | How many constraints of its own each instance's method has, by its
    -- binding. Its dictionary holds it without them, so a use of the
    -- method gives them.
    declOwn :: M.Map Identifier Int,
    -- | The parameters of each effect, so a handler can make one assignment
    -- for the whole group without naming an operation first.
    declEffects :: M.Map Effect [TyVar]
  }

-- | A record type's constructor, which is its own name, and what it takes to
-- build one.
type RecordEnv = M.Map Label RecordInfo

data RecordInfo = RecordInfo
  { recordOwner :: TyName,
    recordParams :: [TyVar],
    recordFields :: [(Label, Ty)]
  }

recordEnv :: [TypeDecl] -> RecordEnv
recordEnv types =
  M.fromList
    [ (name, RecordInfo (tdName decl) (tdParams decl) fields)
    | decl <- withHiddenRows types,
      TRecord fields <- [tdType decl],
      (name, _) <- constructors decl
    ]

caseEnv :: [TypeDecl] -> CaseEnv
caseEnv types =
  M.fromList
    [ (name, CaseInfo owner params payload cases)
    | TypeDecl {tdName = owner, tdParams = params, tdType = TVariant cases} <- withHiddenRows types,
      (name, payload) <- cases
    ]

-- | An effect's parameters, then its hidden rows: one for each arrow in its
-- operations, and a name's own for each name. See 'Compiler.Types.Layout'.
operationEnv :: M.Map TyName Layout -> [EffectDecl] -> OpEnv
operationEnv layouts decls =
  M.fromList
    [ (opName sig, OpInfo (edName decl) (effectParams layouts decl) (opParam sig) (opResult sig))
    | decl <- decls,
      sig <- edOps decl
    ]

effectEnv :: M.Map TyName Layout -> [EffectDecl] -> M.Map Effect [TyVar]
effectEnv layouts decls = M.fromList [(edName decl, effectParams layouts decl) | decl <- decls]

effectParams :: M.Map TyName Layout -> EffectDecl -> [TyVar]
effectParams layouts decl = edParams decl <> map hiddenRow [0 .. effectRows layouts decl - 1]

-- | The effects whose signatures mention a type variable that is not one of
-- the effect's own parameters.
--
-- Such an effect cannot be an import, because the host cannot make a value of
-- unknown type. It must be handled inside the program.
--
-- A parameter does not count. @error<e>@ is answered by the row, so its
-- argument is a real type by the time the world is written, and
-- 'boundaryCheck' is what says the argument is settled.
--
-- A variable that only a parameter that holds nothing takes ('realVars')
-- does not count: @frame: Widget<k> -> Unit@ sends the same thing whatever
-- @k@ is.
polymorphicEffects :: TypeTable -> [EffectDecl] -> S.Set Effect
polymorphicEffects table decls =
  S.fromList
    [ edName decl
    | decl <- decls,
      sig <- edOps decl,
      let free = realVars table (opParam sig) <> realVars table (opResult sig),
      not (S.null (free `S.difference` S.fromList (edParams decl)))
    ]

surfaceVars :: Ty -> S.Set TyVar
surfaceVars = \case
  TConstrained ty constraints -> surfaceVars ty <> S.fromList (map snd constraints)
  TInt -> mempty
  TBool -> mempty
  TString -> mempty
  TChar -> mempty
  TFloat -> mempty
  TInt64 -> mempty
  TRecord fields -> foldMap (surfaceVars . snd) fields
  TVariant cases -> foldMap (surfaceVars . snd) cases
  TNamed _ args -> foldMap surfaceVars args
  TArray held -> surfaceVars held
  TUnit -> mempty
  TVar var -> S.singleton var
  TApply var args -> S.insert var (foldMap surfaceVars args)
  TFun from to -> foldMap surfaceVars from <> surfaceVars to

-------------------------------------------------------------------------------
-- schemes
-------------------------------------------------------------------------------

mono :: Type -> Scheme
mono ty = Scheme [] [] ty []

-- | Give the scheme's quantified variables fresh solvable ones, and each
-- constraint at the types the use gives it.
instantiateWith :: Scheme -> Infer (Type, [(TyName, Type)])
instantiateWith (Scheme typeVars rowVars ty constraints) = do
  types <- traverse (\var -> (,) var <$> freshType) typeVars
  rows <- traverse (\var -> (,) var <$> freshRow) rowVars
  let subst = Subst (M.fromList types) (M.fromList rows)
  pure (applyType subst ty, [(cls, applyType subst (TypeVar v)) | (cls, v) <- constraints])

-- | Quantify over what the environment does not already hold.
generalise :: TypeEnv -> Type -> Infer Scheme
generalise env ty = do
  before <- currentSubst
  let boundBefore = foldMap (schemeTypeFree . applyScheme before) (M.elems env)
  -- A number use on a variable this would quantify is an int instead.
  settleNumbers (`S.notMember` boundBefore)
  ty' <- zonkType ty
  subst <- currentSubst
  let bound = map (applyScheme subst) (M.elems env)
      boundTypeVars = foldMap schemeTypeFree bound
      boundRowVars = foldMap schemeRowFree bound
  pure
    Scheme
      { schemeTypeVars = S.toList (typeFree ty' `S.difference` boundTypeVars),
        schemeRowVars = S.toList (rowFreeOfType ty' `S.difference` boundRowVars),
        schemeType = ty',
        schemeConstraints = []
      }
  where
    schemeTypeFree scheme =
      typeFree (schemeType scheme) `S.difference` S.fromList (schemeTypeVars scheme)
    schemeRowFree scheme =
      rowFreeOfType (schemeType scheme) `S.difference` S.fromList (schemeRowVars scheme)

-- | Settle every kept number use on a variable the test picks: it becomes
-- an int. A use whose type is known by now is checked, and any other is
-- kept.
settleNumbers :: (TypeVarId -> Bool) -> Infer ()
settleNumbers picks = do
  kept <- takeNumberUses
  rest <- concat <$> traverse (fmap maybeToList . settleNumber picks) kept
  putNumberUses rest

-- | One number use: checked when its type is known, made an int when it is
-- a variable the test picks, and given back to keep otherwise.
settleNumber :: (TypeVarId -> Bool) -> NumberUse -> Infer (Maybe NumberUse)
settleNumber picks use = do
  ty <- zonkType (numberType use)
  kind <- numberKind (numberSpan use) ty
  case ty of
    TypeVar v
      | picks v -> Nothing <$ unify (numberSpan use) TypeInt ty
      | otherwise -> pure (Just use {numberType = ty})
    _
      | numberFits (numberClass use) kind -> pure Nothing
      | otherwise -> Nothing <$ unify (numberSpan use) TypeInt ty

-- | What an operand of @+@ or @<@ is, looking under a declared name.
data NumberKind = NumberInt | NumberInt64 | NumberFloat | NumberChar | NumberUnknown | NotANumber
  deriving (Eq)

numberKind :: Span -> Type -> Infer NumberKind
numberKind ann ty = do
  ty' <- zonkType ty
  case ty' of
    TypeVar _ -> pure NumberUnknown
    TypeInt -> pure NumberInt
    TypeFloat -> pure NumberFloat
    TypeInt64 -> pure NumberInt64
    TypeChar -> pure NumberChar
    TypeNamed {} -> do
      let under target kind next = do
            fits <- trying (unify ann target ty')
            if fits then pure kind else next
      under TypeInt NumberInt (under TypeInt64 NumberInt64 (under TypeFloat NumberFloat (under TypeChar NumberChar (pure NotANumber))))
    _ -> pure NotANumber

-- | Whether a use of this class takes it.
numberFits :: NumberClass -> NumberKind -> Bool
numberFits use = \case
  NumberChar -> use == NumberOrders
  NumberFloat -> use /= NumberIntegral
  NotANumber -> False
  _ -> True

typeFree :: Type -> S.Set TypeVarId
typeFree = \case
  TypeVar var -> S.singleton var
  TypeRigid {} -> mempty
  TypeInt -> mempty
  TypeBool -> mempty
  TypeString -> mempty
  TypeChar -> mempty
  TypeFloat -> mempty
  TypeInt64 -> mempty
  TypeRecord fields tailVar ->
    foldMap (typeFree . snd) fields <> maybe mempty S.singleton tailVar
  -- The tail is a variable, so it is free until something solves it.
  TypeVariant cases tailVar ->
    foldMap (typeFree . snd) cases <> maybe mempty S.singleton tailVar
  TypeNamed _ args -> foldMap typeFree args
  TypeApply held args -> typeFree held <> foldMap typeFree args
  TypeArray held -> typeFree held
  TypeUnit -> mempty
  -- A row carries the arguments of every label it has, so a type variable
  -- can be free inside one.
  TypeFun from row to -> foldMap typeFree from <> typeFreeOfRow row <> typeFree to
  TypeRow row -> typeFreeOfRow row

typeFreeOfRow :: Row -> S.Set TypeVarId
typeFreeOfRow = \case
  RowEmpty -> mempty
  RowVar _ -> mempty
  RowExtend _ args rest -> foldMap typeFree args <> typeFreeOfRow rest

rowFreeOfType :: Type -> S.Set RowVarId
rowFreeOfType = \case
  TypeVar _ -> mempty
  TypeRigid {} -> mempty
  TypeInt -> mempty
  TypeBool -> mempty
  TypeString -> mempty
  TypeChar -> mempty
  TypeFloat -> mempty
  TypeInt64 -> mempty
  TypeRecord fields _ -> foldMap (rowFreeOfType . snd) fields
  TypeVariant cases _ -> foldMap (rowFreeOfType . snd) cases
  TypeNamed _ args -> foldMap rowFreeOfType args
  TypeApply held args -> rowFreeOfType held <> foldMap rowFreeOfType args
  TypeArray held -> rowFreeOfType held
  TypeUnit -> mempty
  TypeFun from row to ->
    foldMap rowFreeOfType from <> rowFreeOfRow row <> rowFreeOfType to
  TypeRow row -> rowFreeOfRow row

-- | The row variables a row has, counting the ones inside its arguments.
rowFreeOfRow :: Row -> S.Set RowVarId
rowFreeOfRow row =
  rowFree row <> case row of
    RowExtend _ args rest -> foldMap rowFreeOfType args <> rowFreeOfRow rest
    _ -> mempty

rowFree :: Row -> S.Set RowVarId
rowFree = \case
  RowEmpty -> mempty
  RowVar var -> S.singleton var
  RowExtend _ _ rest -> rowFree rest

-------------------------------------------------------------------------------
-- signatures
-------------------------------------------------------------------------------

-- | Read one operation's parameter and result type.
--
-- A signature may be polymorphic, as in @fail : unit -> a@. Both halves share
-- one assignment, so the same name means the same variable, and a fresh
-- assignment is made at every use.
--
-- @given@ holds the effect's own parameters, already fixed by the caller and
-- carried in the row. Every other variable is fresh here, which is the
-- difference between @throw : e -> a@ answering with anything and taking
-- whatever the row says.
--
-- @own@ makes each of those other variables. A perform gives a fresh one,
-- because the perform is where the type is chosen. A clause gives a rigid
-- one, because the clause has to serve every choice. They come back first,
-- so a clause can check none of them got out.
instantiateOp ::
  (TyVar -> Infer Type) -> M.Map TyVar Type -> OpInfo -> Infer ([Type], Type, Type)
instantiateOp own given info = do
  let free = surfaceVars (oiParam info) <> surfaceVars (oiResult info)
      names = S.toList (free `S.difference` M.keysSet given)
  pairs <- traverse (\name -> (,) name <$> own name) names
  let assign = given <> M.fromList pairs
      rows = [row | v <- oiParams info, isHiddenRow v, Just (TypeRow row) <- [M.lookup v given]]
  typed <- fromRows mempty rows rows assign [oiParam info, oiResult info]
  -- fromRows gives one type for each it is given.
  let (param, result) = case typed of
        [p, r] -> (p, r)
        _ -> (TypeUnit, TypeUnit)
  pure (map snd pairs, param, result)

-- | The other direction, for the types a boundary can name.
--
-- 'Nothing' for a variable or an arrow, because neither has a surface type
-- that means anything at a boundary.
-- | What a program that answers @Step<o, i, a>@ gives its host and takes
-- from it: @o@ and @i@. The end value @a@ does not cross, so it may be
-- anything. See 'Compiler.Types.stepType'.
stepParts :: Type -> Maybe (Ty, Ty)
stepParts = \case
  TypeNamed (TyName "Step") (out : back : _) -> (,) <$> toSurface out <*> toSurface back
  _ -> Nothing

toSurface :: Type -> Maybe Ty
toSurface = \case
  TypeInt -> Just TInt
  TypeBool -> Just TBool
  TypeString -> Just TString
  TypeChar -> Just TChar
  TypeFloat -> Just TFloat
  TypeInt64 -> Just TInt64
  TypeUnit -> Just TUnit
  -- An open record has no surface form, the same as an open variant.
  TypeRecord fields Nothing ->
    TRecord <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) fields
  -- An open variant has no surface form, because no syntax writes one. So it
  -- cannot be the answer of a program and it cannot cross a boundary.
  TypeVariant cases Nothing ->
    TVariant <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) cases
  TypeNamed name args -> TNamed name <$> traverse toSurface (fst (splitRows args))
  TypeArray held -> TArray <$> toSurface held
  _ -> Nothing

-------------------------------------------------------------------------------
-- inference
-------------------------------------------------------------------------------

-- | Typecheck a program. The effects in the result are the ones it does not
-- handle, with the arguments they are used at, which is what phase 6 turns
-- into imports.
typecheck :: Program Span -> Either TypeError (Type, [(Effect, [Ty])])
typecheck program = (\(_, ty, imports) -> (ty, imports)) <$> typecheckTyped program

-- | The same, and the program again with what was learnt on every node.
--
-- Every unit is checked on its own, with nothing cached. See
-- 'typecheckCached'.
typecheckTyped ::
  Program Span -> Either TypeError (Program Typed, Type, [(Effect, [Ty])])
typecheckTyped program = let (result, _, _) = typecheckCached emptyTypeCache program in result

-------------------------------------------------------------------------------
-- units, checked once
-------------------------------------------------------------------------------

-- | What checking a unit gave, kept by a key that says everything the check
-- read. Spans and the parser's made-up names count from where the unit
-- starts, so a unit that moves down the file still finds its entry.
newtype TypeCache = TypeCache (M.Map UnitHash Entry)

emptyTypeCache :: TypeCache
emptyTypeCache = TypeCache mempty

-- | Both caches' entries. An entry is what checking one unit gave, under
-- that unit's key, so two caches never disagree about a key.
unionTypeCache :: TypeCache -> TypeCache -> TypeCache
unionTypeCache (TypeCache a) (TypeCache b) = TypeCache (M.union a b)

-- | The key of every entry. A key a cache did not have before a build is a
-- unit the build checked.
typeCacheKeys :: TypeCache -> S.Set UnitHash
typeCacheKeys (TypeCache entries) = M.keysSet entries

data Entry = Entry
  { entryChecked :: Checked,
    -- | The hash of what a unit that names this one can see of it.
    entryInterface :: UnitHash
  }

-- | A value unit, checked. Everything in it is already zonked.
data Checked
  = CheckedLet (Expr Typed) Scheme
  | CheckedGroup [RecBinding (Expr Typed)] [Type] [Scheme]

-- | How many units came from the cache, and how many were checked.
data CacheStats = CacheStats
  { cacheHits :: Int,
    cacheMisses :: Int
  }
  deriving (Eq, Show)

-- | What a program names and does not define: values another file defines,
-- each checked in its own file. Each has its scheme, and the interface a
-- key holds for it, under the name the whole program knows it by. A unit
-- that names one is then checked as it would be inside the whole program,
-- and has the same key.
data Imported = Imported
  { importedSchemes :: TypeEnv,
    importedInterfaces :: M.Map Ref UnitHash,
    -- | Each value as its own file's check left it, with its interface.
    -- The check of a whole program, which has these values in it, takes
    -- each from here and does not make its key. See 'checkedOnly'.
    importedChecked :: M.Map Ref (Checked, UnitHash)
  }

instance Semigroup Imported where
  Imported a b c <> Imported a' b' c' = Imported (M.union a a') (M.union b b') (M.union c c')

instance Monoid Imported where
  mempty = Imported mempty mempty mempty

-- | Only the checked values, for the check of a program that has them in
-- it. Their schemes and interfaces are found where they are placed, so
-- none of them is outside it.
checkedOnly :: Imported -> Imported
checkedOnly imported = mempty {importedChecked = importedChecked imported}

-- | Typecheck a program a unit at a time, taking what it can from the cache.
--
-- A value unit is checked alone, in an environment that holds only the
-- schemes of the units before it, with the counter starting at zero. That is
-- the same work the block does when it reaches the unit, in the same order,
-- so it fails exactly where the block would.
--
-- A unit can stand alone only when its scheme is closed. A binding that is
-- not a value is not generalised, so a later use can still settle a variable
-- in its type. The first unit like that, and everything after it, is checked
-- with the entry point as one block, the way the whole program used to be.
--
-- The key of a unit is its text with spans counted from its start, and the
-- interface of every unit it names. An interface is the scheme each name
-- gets, with its variables numbered in order, and the hashes of the types and
-- effects the scheme mentions. So an edit inside a body that changes no
-- scheme changes no key after it.
--
-- The cache that comes back holds what this program used and nothing more.
typecheckCached ::
  TypeCache ->
  Program Span ->
  (Either TypeError (Program Typed, Type, [(Effect, [Ty])]), TypeCache, CacheStats)
typecheckCached cache program =
  let (result, cache', stats, _) = typecheckCachedWith mempty cache program
   in (result, cache', stats)

-- | 'typecheckCached' for a program that names values it does not define,
-- and what its own values give a file that imports them.
typecheckCachedWith ::
  Imported ->
  TypeCache ->
  Program Span ->
  (Either TypeError (Program Typed, Type, [(Effect, [Ty])]), TypeCache, CacheStats, Imported)
typecheckCachedWith imported cache program =
  first4 (fmap (\(body, (answer, imports)) -> (program {pBody = widenInt64 table body, pTests = []}, answer, imports))) $
    checkUnits imported cache program $ \ops env expr -> do
      (body, row) <- inferFile ops env expr
      closeRow row
      -- What nothing said is a number of another type is an int.
      settleNumbers (const True)
      labels <- nubBy sameLabel . rowLabels <$> zonkRow row
      imports <- traverse (boundaryCheck polymorphic) labels
      -- Elaborating settles the number uses left, so the substitution is
      -- read after it.
      elaborated <- elaborate ops body
      subst <- currentSubst
      body' <- expandSpreads (fmap (zonkTyped subst) elaborated)
      pure (body', (applyType subst (typeOf body), imports))
  where
    polymorphic = polymorphicEffects table (pDecls program)
    boundaryCheck polymorphic' (label, args)
      | S.member label polymorphic' = throwType (PolymorphicBoundaryEffect bodyAnn label)
      | otherwise = case traverse toSurface (fst (splitRows args)) of
          Just surfaces -> pure (label, surfaces)
          Nothing -> throwType (PolymorphicBoundaryEffect bodyAnn label)
    bodyAnn = exprAnn (pBody program)
    sameLabel (a, _) (b, _) = a == b
    table = typeTable (pTypes program)

-- | 'typecheckOpen', a unit at a time, taking what it can from the cache.
--
-- A test is checked this way. What it reaches is bindings the program's
-- own check has just checked, so with that check's cache every one of them
-- is found, and only the test's own body is new work. Checked as one block,
-- a test that reaches the whole game made the whole game one substitution.
typecheckOpenCached ::
  TypeCache ->
  Program Span ->
  (Either TypeError (Expr Typed, [Effect]), TypeCache, CacheStats)
typecheckOpenCached cache program =
  dropFourth . first4 (fmap (Bifunctor.first (widenInt64 (typeTable (pTypes program))))) $ checkUnits mempty cache program $ \ops env expr -> do
    (body, row) <- infer ops env expr
    closeRow row
    settleNumbers (const True)
    labels <- rowLabels <$> zonkRow row
    elaborated <- elaborate ops body
    subst <- currentSubst
    body' <- expandSpreads (fmap (zonkTyped subst) elaborated)
    pure (body', nub (map fst labels))

-- | Every type error of a program, one for each unit that has one, and the
-- entry point's, for an editor that shows them all at once.
--
-- A unit that fails gives each name it binds a type that agrees with
-- anything: a variable, quantified, so each use is fresh. The units after it
-- are checked as if it had worked, and a use of its names reports nothing of
-- its own. What is not a unit at the head of the block is checked as one
-- block at the end, the way 'typecheckCached' checks it, so an error there
-- ends what that block reports.
--
-- Beside the errors come the units that did check, each with its typed
-- tree, for an editor that asks what type something has.
typecheckEveryUnit :: TypeCache -> Program Span -> ([TypeError], [TypedUnit], TypeCache)
typecheckEveryUnit = typecheckEveryUnitWith mempty

-- | 'typecheckEveryUnit', taking each library value as its own file's
-- check left it, by name, the way 'typecheckCachedWith' does. A library
-- checked when it was linked, so none of its units has an error to give.
typecheckEveryUnitWith :: Imported -> TypeCache -> Program Span -> ([TypeError], [TypedUnit], TypeCache)
typecheckEveryUnitWith imported (TypeCache cache) program =
  (\(errors, typed, used) -> (defaultErrors program <> errors, typed, used)) $
    walk values (pBody program) mempty declInterfaces mempty [] []
  where
    table = typeTable (pTypes program)
    ops = declsOf program
    units = splitUnits program
    (hashes, _) = unitHashes units
    numbered = zip3 (map UnitId [0 ..]) (unitList units) hashes
    isDecl = \case
      UnitTypes _ -> True
      UnitEffect _ -> True
      UnitClass _ -> True
      _ -> False
    declInterfaces = M.fromList [(unitId, hash) | (unitId, unit, hash) <- numbered, isDecl (unitBody unit)]
    declHashes =
      M.fromList
        [ (ref, hash)
        | (_, unit, hash) <- numbered,
          isDecl (unitBody unit),
          ref <- unitDefines (unitBody unit)
        ]
    values = [(unitId, unit) | (unitId, unit, _) <- numbered, not (isDecl (unitBody unit))]
    -- A type that agrees with anything, and an interface no real unit has.
    hole = Scheme [TypeVarId 0] [] (TypeVar (TypeVarId 0)) []
    holeInterface = hashText "a unit that did not check"

    walk ((unitId, unit) : more) expr@(Expr ann body) env interfaces used errors typed =
      case known of
        -- Its own file's check has it, and this is the same unit.
        Just (checked, interface) -> accept (schemesOf checked) interface used errors (typedOf checked : typed)
        Nothing -> case M.lookup key cache of
          Just entry ->
            let checked = shiftChecked start (entryChecked entry)
             in accept (schemesOf checked) (entryInterface entry) (M.insert key entry used) errors (typedOf checked : typed)
          Nothing -> case runInferFrom (pastSchemes seen) table (checkUnit ops seen body) of
            Left err -> accept (map (const hole) bound) holeInterface used (err : errors) typed
            Right Nothing -> rest
            Right (Just checked) ->
              let entry = Entry (shiftChecked (negate start) checked) (interfaceOf checked)
               in accept (schemesOf checked) (entryInterface entry) (M.insert key entry used) errors (typedOf checked : typed)
      where
        start = spanStart ann
        key = typeKey start unit interfaces
        known = listToMaybe [c | ref@(RefValue _) <- unitDefines (unitBody unit), Just c <- [M.lookup ref (importedChecked imported)]]
        seen = M.restrictKeys env (S.fromList [name | RefValue name <- M.keys (unitUses unit)])
        rest = finish expr env used errors typed
        (bound, after) = case body of
          Let name _ _ letBody -> ([name], Just letBody)
          LetRec group letBody -> (map rbName group, Just letBody)
          _ -> ([], Nothing)
        typedOf checked = TypedUnit (Span start (spanEnd ann)) (zip bound (schemesOf checked)) (treesOf checked)
        treesOf = \case
          CheckedLet tree _ -> [tree]
          CheckedGroup group _ _ -> map rbBody group
        accept schemes interface used' errors' typed' = case after of
          Just letBody ->
            walk
              more
              letBody
              (foldr (\(name, scheme) -> M.insert name (canonicalScheme scheme)) env (zip bound schemes))
              (M.insert unitId interface interfaces)
              used'
              errors'
              typed'
          Nothing -> finish expr env used' errors' typed'
    walk _ expr env _ used errors typed = finish expr env used errors typed

    finish expr env used errors typed =
      let (lastErrors, lastTyped) = case runInferFrom (pastSchemes env) table (checkRest env expr) of
            Left err -> ([err], [])
            Right tree -> ([], [TypedUnit (exprAnn expr) [] [tree]])
       in (reverse errors <> lastErrors, reverse typed <> lastTyped, TypeCache used)

    checkRest env expr = do
      (tree, row) <- inferFile ops env expr
      closeRow row
      elaborated <- elaborate ops tree
      subst <- currentSubst
      pure (fmap (zonkTyped subst) elaborated)

    interfaceOf checked =
      hashText . unlines $
        "interface"
          : concat
            [ show (canonicalScheme scheme)
                : [ show ref <> " " <> renderHash hash
                  | ref <- schemeRefs scheme,
                    Just hash <- [M.lookup ref declHashes]
                  ]
            | scheme <- schemesOf checked
            ]

-- | A unit that checked: where it is, the scheme of each name it binds,
-- and its typed trees, every node with its span and its type.
data TypedUnit = TypedUnit
  { typedUnitSpan :: Span,
    typedUnitNames :: [(Identifier, Scheme)],
    typedUnitTrees :: [Expr Typed]
  }

-- | A type on its own, its variables named a, b and on in the order it
-- meets them.
--
-- An arrow's row that is only a variable is left out: it says the function
-- performs whatever its caller may, which is what a pure function's type
-- says, and every function would wear it. A row with an effect in it keeps
-- the effect, and loses only its tail.
renderTypeAlone :: Type -> String
renderTypeAlone ty = renderType (namesAlone ty) (quietType ty)

-- | The names 'renderTypeAlone' gives a type's variables.
namesAlone :: Type -> Names
namesAlone ty = nameVars (typeVarsInOrder plain) (rowVarsOfTypeInOrder plain)
  where
    plain = quietType ty

-- | A type with only the effects on its arrows, and no row tails.
quietType :: Type -> Type
quietType ty = plain
  where
    plain = quiet ty
    quiet = \case
      TypeFun from row to -> TypeFun (map quiet from) (quietRow row) (quiet to)
      TypeRecord fields tailVar -> TypeRecord [(label, quiet t) | (label, t) <- fields] tailVar
      TypeVariant cases tailVar -> TypeVariant [(label, quiet t) | (label, t) <- cases] tailVar
      TypeNamed name args -> TypeNamed name (map quiet args)
      TypeApply held args -> TypeApply (quiet held) (map quiet args)
      TypeArray held -> TypeArray (quiet held)
      TypeRow row -> TypeRow (quietRow row)
      other -> other
    quietRow = \case
      RowExtend label args rest -> RowExtend label (map quiet args) (quietRow rest)
      _ -> RowEmpty

-- | A scheme on its own, with what it needs after @where@, the way a
-- signature writes it.
renderSchemeAlone :: Scheme -> String
renderSchemeAlone = renderSchemeWith id

-- | The same, with the type changed first, the way the hover names a
-- variant it knows.
renderSchemeWith :: (Type -> Type) -> Scheme -> String
renderSchemeWith change scheme = case schemeConstraints scheme of
  [] -> renderTypeAlone (change (schemeType scheme))
  constraints ->
    let Names typeNames _ = namesAlone (change (schemeType scheme))
     in renderTypeAlone (change (schemeType scheme))
          <> " where "
          <> intercalate ", " [T.unpack (baseName c) <> " " <> M.findWithDefault "?" v typeNames | (TyName c, v) <- constraints]

first4 :: (a -> a') -> (a, b, c, d) -> (a', b, c, d)
first4 f (a, b, c, d) = (f a, b, c, d)

dropFourth :: (a, b, c, d) -> (a, b, c)
dropFourth (a, b, c, _) = (a, b, c)

-- | The walk both of those share. Each value unit at the head of the block
-- is checked alone or found in the cache, and what is left, with the
-- schemes of every unit before it, goes to the last step. The block that
-- comes back has the units' bindings round what the last step built.
checkUnits ::
  Imported ->
  TypeCache ->
  Program Span ->
  (Decls -> TypeEnv -> Expr Span -> Infer (Expr Typed, r)) ->
  (Either TypeError (Expr Typed, r), TypeCache, CacheStats, Imported)
checkUnits imported (TypeCache cache) program lastStep =
  -- A wrong default is where its type is declared, above every unit, so
  -- it is the error to report. The units are still checked, so the cache
  -- has them once it is put right.
  case (defaultErrors program, walk values (pBody program) (importedSchemes imported) (declInterfaces <> outsideInterfaces) mempty [] mempty (CacheStats 0 0)) of
    (err : _, (_, used, stats, _)) -> (Left err, used, stats, mempty)
    ([], checked) -> checked
  where
    table = typeTable (pTypes program)
    ops = declsOf program
    -- Each imported value is a unit below zero, with the interface its own
    -- file's check gave it.
    outside = zip (M.toList (importedInterfaces imported)) [UnitId (negate i) | i <- [1 ..]]
    outsideInterfaces = M.fromList [(unitId, hash) | ((_, hash), unitId) <- outside]
    units = splitUnitsWith (M.fromList [(ref, unitId) | ((ref, _), unitId) <- outside]) program
    (hashes, _) = unitHashes units
    numbered = zip3 (map UnitId [0 ..]) (unitList units) hashes
    isDecl = \case
      UnitTypes _ -> True
      UnitEffect _ -> True
      UnitClass _ -> True
      _ -> False
    -- A type or an effect is its own interface.
    declInterfaces = M.fromList [(unitId, hash) | (unitId, unit, hash) <- numbered, isDecl (unitBody unit)]
    declHashes =
      M.fromList
        [ (ref, hash)
        | (_, unit, hash) <- numbered,
          isDecl (unitBody unit),
          ref <- unitDefines (unitBody unit)
        ]
    values = [(unitId, unit) | (unitId, unit, _) <- numbered, not (isDecl (unitBody unit))]

    walk ((unitId, unit) : more) expr@(Expr ann body) env interfaces found wrappers used stats =
      case known of
        -- Its own file's check has it, and this is the same unit.
        Just (checked, interface) -> accept id checked interface stats {cacheHits = cacheHits stats + 1}
        Nothing -> case M.lookup key cache of
          Just entry ->
            accept (M.insert key entry) (shiftChecked start (entryChecked entry)) (entryInterface entry) stats {cacheHits = cacheHits stats + 1}
          Nothing -> case runInferFrom (pastSchemes seen) table (checkUnit ops seen body) of
            Left err -> (Left err, TypeCache used, stats, mempty)
            Right Nothing -> rest
            Right (Just checked) ->
              let entry = Entry (shiftChecked (negate start) checked) (interfaceOf checked)
               in accept (M.insert key entry) checked (entryInterface entry) stats {cacheMisses = cacheMisses stats + 1}
      where
        start = spanStart ann
        key = typeKey start unit interfaces
        known = listToMaybe [c | ref@(RefValue _) <- unitDefines (unitBody unit), Just c <- [M.lookup ref (importedChecked imported)]]
        -- Only what the unit names, so how it is numbered depends on its
        -- key alone.
        seen = M.restrictKeys env (S.fromList [name | RefValue name <- M.keys (unitUses unit)])
        rest = finish expr env interfaces found wrappers used stats
        accept keep checked interface stats' = case (checked, body) of
          (CheckedLet bound' scheme, Let name said _ letBody) ->
            next
              letBody
              (M.insert name (canonicalScheme scheme) env)
              (\inner -> node ann (typeOf inner) [typeOf bound'] (Let name said bound' inner))
          (CheckedGroup typed binders schemes, LetRec group letBody) ->
            next
              letBody
              (foldr (\(b, scheme) -> M.insert (rbName b) (canonicalScheme scheme)) env (zip group schemes))
              (\inner -> node ann (typeOf inner) binders (LetRec typed inner))
          -- The units are the head of the block, in order, so this does not
          -- happen. If it did, the block is still checked.
          _ -> rest
          where
            next letBody env' wrap =
              walk
                more
                letBody
                env'
                (M.insert unitId interface interfaces)
                (M.insert unitId checked found)
                (wrap : wrappers)
                (keep used)
                stats'
    walk _ expr env interfaces found wrappers used stats = finish expr env interfaces found wrappers used stats

    finish expr env interfaces found wrappers used stats =
      ( fmap (\(inner, r) -> (foldl' (flip ($)) inner wrappers, r)) $
          runInferFrom (pastSchemes env) table (lastStep ops env expr),
        TypeCache used,
        stats,
        ownValues env interfaces found
      )

    -- What each value unit that stood alone gives a file that imports it.
    ownValues env interfaces found =
      Imported
        (M.restrictKeys env (S.fromList [name | (RefValue name, _, _) <- own]))
        (M.fromList [(ref, hash) | (ref, hash, _) <- own])
        (M.fromList [(ref, (checked, hash)) | (ref, hash, checked) <- own])
      where
        own =
          [ (ref, hash, checked)
          | (unitId, unit) <- values,
            Just hash <- [M.lookup unitId interfaces],
            Just checked <- [M.lookup unitId found],
            ref@(RefValue _) <- unitDefines (unitBody unit)
          ]

    -- What a unit that names this one can see of it.
    interfaceOf checked =
      hashText . unlines $
        "interface"
          : concat
            [ show (canonicalScheme scheme)
                : [ show ref <> " " <> renderHash hash
                  | ref <- schemeRefs scheme,
                    Just hash <- [M.lookup ref declHashes]
                  ]
            | scheme <- schemesOf checked
            ]

-- | A written type's arguments: what an instance's variables stand for.
argsOf :: Ty -> [Ty]
argsOf = \case
  TNamed _ args -> args
  TArray held -> [held]
  _ -> []

-- | Everything a program's declarations say.
declsOf :: Program a -> Decls
declsOf program =
  Decls
    { declOps = operationEnv layouts (pDecls program),
      declCases = caseEnv (pTypes program),
      declRecords = recordEnv (pTypes program),
      declMethods =
        M.fromList
          [ (msName m, (cdName c, cdParam c, msType m))
          | c <- pClasses program,
            m <- cdMethods c
          ],
      declInstances =
        M.fromListWith
          (<>)
          [ (method, M.singleton (instanceHead (inType i)) held)
          | i <- pInstances program,
            (method, held) <- inMethods i
          ],
      declDictionaries =
        M.fromListWith
          (<>)
          [(inClass i, M.singleton (instanceHead (inType i)) (inDictionary i)) | i <- pInstances program],
      declClasses =
        M.fromList
          [(cdName c, (cdParam c, [(msName m, msType m) | m <- cdMethods c], cdSupers c)) | c <- pClasses program],
      declContexts =
        M.fromList
          [ ((inClass i, instanceHead (inType i)), ([v | TVar v <- argsOf (inType i)], inContext i))
          | i <- pInstances program
          ],
      declInstanceBindings =
        [held | i <- pInstances program, held <- inDictionary i : map snd (inMethods i)],
      declOwn =
        M.fromList
          [ (held, length (ownConstraints (msType m)))
          | i <- pInstances program,
            (method, held) <- inMethods i,
            c <- pClasses program,
            cdName c == inClass i,
            m <- cdMethods c,
            msName m == method
          ],
      declEffects = effectEnv layouts (pDecls program)
    }
  where
    layouts = rowLayouts (typeTable (pTypes program))

-- | Typecheck a program's block, and say which effects it performs.
--
-- Nothing here asks what a host could serve. A test's block is checked
-- against what a test may perform instead, and a test never reaches a host.
typecheckOpen :: Program Span -> Either TypeError (Expr Typed, [Effect])
typecheckOpen program = runInfer (typeTable (pTypes program)) $ do
  traverse_ throwType (take 1 (defaultErrors program))
  (body, row) <- infer (declsOf program) mempty (pBody program)
  closeRow row
  settleNumbers (const True)
  labels <- rowLabels <$> zonkRow row
  elaborated <- elaborate (declsOf program) body
  subst <- currentSubst
  body' <- expandSpreads (fmap (zonkTyped subst) elaborated)
  pure (widenInt64 (typeTable (pTypes program)) body', nub (map fst labels))

-- | Each whole-number literal the typechecker made an @Int64@ holds an
-- @Int64@, and each @truncate@ that answers one truncates to 64 bits. A
-- literal is typed by its use, so only once every type is known can a
-- machine be told which it is. A @take@ or @drop@ of an array becomes the
-- @slice@ it is, for the same reason.
widenInt64 :: TypeTable -> Expr Typed -> Expr Typed
widenInt64 table = go
  where
    go (Expr ann body) = Expr ann (widen ann (fmap go body))
    wide ann = repOf table (typedType ann) == RInt64
    widen ann = \case
      Lit (LInt n) | wide ann -> Lit (LInt64 (fromIntegral n))
      Prim PTruncate operands | wide ann -> Prim PTruncate64 operands
      -- @take@ and @drop@ on an array are a @slice@, which clamps its ends
      -- as they clamp the count.
      Prim PTake [held, count] | array ann -> Prim PSlice [held, int ann 0, count]
      Prim PDrop [held, count] | array ann -> Prim PSlice [held, count, int ann 2147483647]
      other -> other
    array ann = case typedType ann of
      TypeArray _ -> True
      _ -> False
    int ann n = Expr ann {typedType = TypeInt, typedBinders = []} (Lit (LInt n))

-- | The @()@ the parser puts where an @if@ has no @else@. Nothing written
-- has an empty span.
noElse :: Expr Span -> Bool
noElse (Expr (Span start end) body) = case body of
  Lit LUnit -> start == end
  _ -> False

-- | Each field's default, checked where its type is declared, against the
-- field's type with the type's parameters rigid: a default has to suit
-- every record of the type, whatever its parameters are. So a wrong one is
-- an error there, even if nothing leaves the field out.
defaultErrors :: Program a -> [TypeError]
defaultErrors program =
  [ err
  | decl <- pTypes program,
    TRecord fields <- [tdType decl],
    (f, e) <- tdDefaults decl,
    Just ty <- [lookup f fields],
    Left err <- [runInfer table (checkDefault decl f ty e)]
  ]
  where
    table = typeTable (pTypes program)
    ops = declsOf program
    checkDefault decl f ty e = do
      assign <- M.fromList <$> traverse (\v -> (,) v . TypeRigid v <$> freshTypeVar) (tdParams decl)
      wanted <- fromSurface assign ty
      (typed, _) <- checkAgainst ops mempty wanted e
      catchType (unify (exprAnn e) wanted (typeOf typed)) $ \case
        TypeMismatch {} -> do
          wanted' <- zonkType wanted
          got <- zonkType (typeOf typed)
          throwType (DefaultMismatch (exprAnn e) (tdName decl) f wanted' got)
        other -> throwType other

-- | Check one value unit alone. 'Nothing' when its scheme is not closed, so
-- it cannot stand alone.
checkUnit :: Decls -> TypeEnv -> ExprF (Expr Span) -> Infer (Maybe Checked)
checkUnit ops env = \case
  Let name said bound _ -> do
    (bound', row, scheme) <- inferBinding ops env (name, exprAnn bound) said bound
    -- A unit may call a function, and the function may perform. Then the
    -- binding runs something where it is, so it is not checked alone.
    performed <- rowLabels <$> zonkRow row
    subst <- currentSubst
    let scheme' = applyScheme subst scheme
    if closedScheme scheme' && null performed
      then do
        plan <- planDictionaries ops
        built <- elaborateBinding ops plan mempty (name, exprAnn bound) bound'
        settled <- currentSubst
        Just . (`CheckedLet` scheme') <$> expandSpreads (fmap (zonkTyped settled) built)
      else pure Nothing
  LetRec group _ -> do
    (typed, binders, schemes) <- inferGroup ops env group
    subst <- currentSubst
    let schemes' = map (applyScheme subst) schemes
    if all closedScheme schemes'
      then do
        plan <- planDictionaries ops
        (elaborated, binders') <- elaborateGroup ops plan mempty typed binders
        settled <- currentSubst
        built <- traverse (\b -> (\body -> b {rbBody = body}) <$> expandSpreads (fmap (zonkTyped settled) (rbBody b))) elaborated
        pure (Just (CheckedGroup built (map (applyType settled) binders') schemes'))
      else pure Nothing
  _ -> pure Nothing

-- | A number past every variable the schemes quantify. They are closed, so
-- that is every variable in them.
pastSchemes :: TypeEnv -> Int
pastSchemes env =
  1
    + maximum
      ( 0
          : concat
            [ [n | TypeVarId n <- schemeTypeVars scheme] <> [n | RowVarId n <- schemeRowVars scheme]
            | scheme <- M.elems env
            ]
      )

-- | Build every spread out into the record it makes, once inference is over
-- and every type is as known as it will be.
--
-- @{ ...g, food: f }@ becomes the base bound to a name, each field written
-- bound in the order it was written, and then every field of the result:
-- the ones written by name, and the rest read off the base. So the order
-- things run in is the order they were written, and nothing after the
-- typechecker has a spread to know about.
--
-- That needs every field of the result, so a spread whose record is still
-- open is refused. A function that spreads a record it takes, and says
-- nothing about which record, is one.
expandSpreads :: Expr Typed -> Infer (Expr Typed)
expandSpreads (Expr ann body) = do
  body' <- traverse expandSpreads body
  case body' of
    Spread base fields -> do
      result <- shapeOf (typedSpan ann) (typedType ann)
      case result of
        TypeRecord every Nothing -> pure (spreadOut ann base fields every)
        other -> throwType (SpreadNotKnown (typedSpan ann) other)
    other -> pure (Expr ann other)

-- | The record a spread makes, written out. Its names start with @$@, so no
-- source wrote them, and then the place the spread starts, which keeps them
-- apart from another spread's and moves with it when a cached unit does.
spreadOut :: Typed -> Expr Typed -> [(Label, Expr Typed)] -> [(Label, Type)] -> Expr Typed
spreadOut ann base fields every =
  bindAs held base (foldr bindField record named)
  where
    at = typedSpan ann
    made suffix = Identifier ("$" <> T.pack (show (spanStart at)) <> "spread" <> suffix)
    held = made ""
    named = [(label, made (T.pack (show index)), value) | (index, (label, value)) <- zip [(0 :: Int) ..] fields]
    one ty = Expr (Typed at ty [])
    record =
      one
        (typedType ann)
        ( Record
            [ (label, maybe (one ty (Field (one (typeOf base) (Var held)) label)) (\name -> one ty (Var name)) (lookup label names))
            | (label, ty) <- every
            ]
        )
    names = [(label, name) | (label, name, _) <- named]
    bindField (_, name, value) rest = bindAs name value rest
    bindAs name value rest = Expr (Typed at (typeOf rest) [typeOf value]) (Let name Nothing value rest)

-- | Nothing in it but what it quantifies.
closedScheme :: Scheme -> Bool
closedScheme scheme =
  S.null (typeFree (schemeType scheme) `S.difference` S.fromList (schemeTypeVars scheme))
    && S.null (rowFreeOfType (schemeType scheme) `S.difference` S.fromList (schemeRowVars scheme))

schemesOf :: Checked -> [Scheme]
schemesOf = \case
  CheckedLet _ scheme -> [scheme]
  CheckedGroup _ _ schemes -> schemes

-- | The variables numbered in the order the type meets them, so two schemes
-- that say the same thing are the same value however they were reached.
--
-- This is a rename, done once. 'applyType' would apply the substitution to
-- what it had just put in, so @2 -> 0@ and then @0 -> 1@ would send 2 to 1.
canonicalScheme :: Scheme -> Scheme
canonicalScheme (Scheme _ _ ty constraints) =
  Scheme (M.elems typeVars) (M.elems rowVars) (renameType ty) [(cls, var v) | (cls, v) <- constraints]
  where
    typeVars = M.fromList (zip (nub (typeVarsInOrder ty)) (map TypeVarId [0 ..]))
    rowVars = M.fromList (zip (nub (rowVarsOfTypeInOrder ty)) (map RowVarId [0 ..]))
    var old = M.findWithDefault old old typeVars
    renameType = \case
      TypeVar old -> TypeVar (var old)
      TypeRecord fields tailVar -> TypeRecord (map (fmap renameType) fields) (var <$> tailVar)
      TypeVariant cases tailVar -> TypeVariant (map (fmap renameType) cases) (var <$> tailVar)
      TypeNamed name args -> TypeNamed name (map renameType args)
      TypeApply held args -> TypeApply (renameType held) (map renameType args)
      TypeArray held -> TypeArray (renameType held)
      TypeFun from row to -> TypeFun (map renameType from) (renameRow row) (renameType to)
      TypeRow row -> TypeRow (renameRow row)
      other -> other
    renameRow = \case
      RowVar old -> RowVar (M.findWithDefault old old rowVars)
      RowExtend label args rest -> RowExtend label (map renameType args) (renameRow rest)
      RowEmpty -> RowEmpty

-- | The declared types and effects a scheme mentions.
schemeRefs :: Scheme -> [Ref]
schemeRefs = S.toList . go . schemeType
  where
    go = \case
      TypeNamed name args -> S.insert (RefType name) (foldMap go args)
      TypeApply held args -> go held <> foldMap go args
      TypeArray held -> go held
      TypeRecord fields _ -> foldMap (go . snd) fields
      TypeVariant cases _ -> foldMap (go . snd) cases
      TypeFun from row to -> foldMap go from <> goRow row <> go to
      TypeRow row -> goRow row
      _ -> mempty
    goRow = \case
      RowExtend label args rest -> S.insert (RefEffect label) (foldMap go args <> goRow rest)
      _ -> mempty

-- | The key of a value unit: its tree, with spans and made-up names counted
-- from where it starts, and the interface of every unit it names.
typeKey :: Int -> Unit Span -> M.Map UnitId UnitHash -> UnitHash
typeKey start unit interfaces =
  hashBuilder $
    B.char7 'k'
      <> encodeBody span' (relative (unitBody unit))
      <> foldMap
        ( \(ref, unitId) ->
            encodeRef (relativeRef ref) <> maybe (B.char7 '?') ((B.char7 '+' <>) . hashBytes) (M.lookup unitId interfaces)
        )
        (M.toList (unitUses unit))
  where
    by = negate start
    span' at = case shiftSpan by at of
      Span from to -> B.intDec from <> B.char7 ',' <> B.intDec to <> B.char7 ';'
    relative = \case
      UnitValue name said bound -> UnitValue (shiftMadeUp by name) said (renameExpr (shiftMadeUp by) bound)
      UnitGroup group -> UnitGroup [renameBinding (shiftMadeUp by) b | b <- group]
      other -> other
    relativeRef = \case
      RefValue name -> RefValue (shiftMadeUp by name)
      other -> other

-- | 'Span' 0 0 is a node nothing wrote, which the dictionaries add, and it
-- stays where it is.
shiftSpan :: Int -> Span -> Span
shiftSpan _ (Span 0 0) = Span 0 0
-- The prelude's, which is in no file. See 'Parser.prelude'.
shiftSpan _ here@(Span from _) | inPrelude from = here
shiftSpan by (Span from to) = Span (from + by) (to + by)

-- | Move a checked unit by this many bytes: every span, and every name the
-- parser made up from a position.
shiftChecked :: Int -> Checked -> Checked
shiftChecked by = \case
  CheckedLet bound scheme -> CheckedLet (renameExpr (shiftMadeUp by) (shiftSpans bound)) scheme
  -- 'renameBinding' renames the body as well as the names the binding
  -- binds, so only the spans are moved first.
  CheckedGroup group binders schemes ->
    CheckedGroup
      [renameBinding (shiftMadeUp by) (fmap shiftSpans b) | b <- group]
      binders
      schemes
  where
    shiftSpans = fmap (\t -> t {typedSpan = shiftSpan by (typedSpan t)})

-- | Close the one open tail left at the top level. Every effect the program
-- performs is then a label in the row, and nothing else is.
closeRow :: Row -> Infer ()
closeRow row = do
  row' <- zonkRow row
  maybe (pure ()) (\var -> extendSubst (singleRow var RowEmpty)) (rowTail row')

rowLabels :: Row -> [(Effect, [Type])]
rowLabels = \case
  RowEmpty -> []
  RowVar _ -> []
  RowExtend label args rest -> (label, args) : rowLabels rest

-- | The type of a node, as far as it is known so far.
typeOf :: Expr Typed -> Type
typeOf = typedType . exprAnn

-- | A node, with its type and the types of what it binds.
node :: Span -> Type -> [Type] -> ExprF (Expr Typed) -> Expr Typed
node ann ty binders = Expr (Typed ann ty binders)

-- | The type of an expression, and the effects one evaluation of it performs.
--
-- The tree comes back with that type on every node. The types are the ones
-- known when each node was done, so they still need the final substitution.
-- | What is left of a file's block once its value units are checked: the
-- bindings of the file, and then main. It is checked the way 'infer'
-- checks a block, and a binding other than main may not perform where it
-- is bound. A function runs nothing until it is called, so it may perform
-- when it runs. A binding of a group is a function.
--
-- A library has no main, so none of its bindings may perform.
inferFile :: Decls -> TypeEnv -> Expr Span -> Infer (Expr Typed, Row)
inferFile ops env (Expr ann body) = case body of
  Let identifier said bound letBody -> do
    (bound', boundRow, scheme) <- inferBinding ops env (identifier, exprAnn bound) said bound
    -- main is what the program runs. A keyword is a name only the compiler
    -- binds: a test's run, or a property or a bench, in the program the
    -- test harness builds.
    when (identifier `notElem` map Identifier ["main", "test", "property", "bench"]) $ do
      performed <- rowLabels <$> zonkRow boundRow
      case performed of
        (label, _) : _ -> throwType (TopLevelPerforms (exprAnn bound) identifier label)
        [] -> pure ()
    (letBody', row) <- inferFile ops (M.insert identifier scheme env) letBody
    unifyRow ann boundRow row
    pure
      ( node ann (typeOf letBody') [typeOf bound'] (Let identifier said bound' letBody'),
        row
      )
  LetRec group letBody -> do
    (typed, binders, schemes) <- inferGroup ops env group
    let outer = foldr (\(b, scheme) -> M.insert (rbName b) scheme) env (zip group schemes)
    (letBody', row) <- inferFile ops outer letBody
    pure (node ann (typeOf letBody') binders (LetRec typed letBody'), row)
  _ -> infer ops env (Expr ann body)

infer :: Decls -> TypeEnv -> Expr Span -> Infer (Expr Typed, Row)
infer ops env (Expr ann body) = case body of
  -- A whole number in 32 bits is an int or an Int64, whichever its use
  -- says, and an int when nothing does. One past 32 bits is an Int64.
  Lit lit@(LInt n)
    | n < -2147483648 || n > 2147483647 -> (,) (node ann TypeInt64 [] (Lit lit)) <$> freshRow
    | otherwise -> do
        var <- freshTypeVar
        markIntegral var
        addNumberUse (NumberUse ann NumberIntegral (TypeVar var))
        (,) (node ann (TypeVar var) [] (Lit lit)) <$> freshRow
  Lit lit@(LInt64 _) -> (,) (node ann TypeInt64 [] (Lit lit)) <$> freshRow
  Lit lit@(LBool _) -> (,) (node ann TypeBool [] (Lit lit)) <$> freshRow
  Lit lit@(LString _) -> (,) (node ann TypeString [] (Lit lit)) <$> freshRow
  Lit lit@(LChar _) -> (,) (node ann TypeChar [] (Lit lit)) <$> freshRow
  Lit lit@(LFloat _) -> (,) (node ann TypeFloat [] (Lit lit)) <$> freshRow
  Lit LUnit -> (,) (node ann TypeUnit [] (Lit LUnit)) <$> freshRow
  Var identifier@(Identifier spelled) -> case M.lookup identifier env of
    -- A superclass's dictionary, which the parser put in an instance's
    -- dictionary: the dictionary of that class at a type the record's
    -- signature settles, served the way any use is.
    Nothing
      | Just named <- T.stripPrefix "$super@" spelled -> do
          let cls = TyName named
              inScope = S.fromList [held | held <- declInstanceBindings ops, M.member held env]
          at <- freshType
          dict <- dictionaryType ops cls at
          _ <- addPending $ \n ->
            Pending
              { pendingId = n,
                pendingSpan = ann,
                pendingUse = UseSuper identifier,
                pendingClass = cls,
                pendingType = at,
                pendingInstances = M.findWithDefault mempty cls (declDictionaries ops),
                pendingInScope = inScope
              }
          (,) (node ann dict [] (Var identifier)) <$> freshRow
    Nothing
      | Just (cls, param, written) <- M.lookup identifier (declMethods ops) -> do
          -- A method: the class's type for it, with a fresh variable for
          -- the parameter and for any other variable it writes. Which
          -- instance it means is settled once the type is known.
          let instances = M.findWithDefault mempty identifier (declInstances ops)
              inScope = S.fromList [held | held <- declInstanceBindings ops, M.member held env]
          assign <- traverse (const freshType) (M.fromSet (const ()) (surfaceVars written))
          ty <- fromMethod assign written
          _ <- addPending $ \n ->
            Pending
              { pendingId = n,
                pendingSpan = ann,
                pendingUse = UseMethod identifier,
                pendingClass = cls,
                pendingType = M.findWithDefault TypeUnit param assign,
                pendingInstances = instances,
                pendingInScope = inScope
              }
          -- And a dictionary for each constraint of its own, which the
          -- use gives it after the instance's.
          for_ (zip [0 ..] (ownConstraints written)) $ \(i, (own, v)) ->
            addPending $ \n ->
              Pending
                { pendingId = n,
                  pendingSpan = ann,
                  pendingUse = UseOwn identifier i,
                  pendingClass = own,
                  pendingType = M.findWithDefault TypeUnit v assign,
                  pendingInstances = M.findWithDefault mempty own (declDictionaries ops),
                  pendingInScope = inScope
                }
          (,) (node ann ty [] (Var identifier)) <$> freshRow
      | otherwise -> throwType (UnboundVariable ann identifier)
    Just scheme -> do
      (ty, every) <- instantiateWith scheme
      let inScope = S.fromList [held | held <- declInstanceBindings ops, M.member held env]
          -- An instance's method is used only in its dictionary, which
          -- holds it without its own constraints: a use gives those.
          constraints = take (length every - M.findWithDefault 0 identifier (declOwn ops)) every
      -- A binding with constraints takes a dictionary for each, which an
      -- instance gives or a binding around this one passes on.
      for_ (zip [0 ..] constraints) $ \(i, (cls, at)) -> do
        let dictionaries = M.findWithDefault mempty cls (declDictionaries ops)
        addPending $ \n ->
          Pending
            { pendingId = n,
              pendingSpan = ann,
              pendingUse = UseArgument identifier i,
              pendingClass = cls,
              pendingType = at,
              pendingInstances = dictionaries,
              pendingInScope = inScope
            }
      (,) (node ann ty [] (Var identifier)) <$> freshRow
  -- The body's row moves onto the arrow. Making the closure performs nothing,
  -- so the lambda itself gets a fresh open row.
  -- A type written on the parameter is what it has, with a fresh variable
  -- for each name it writes.
  Lambda params lambdaBody -> do
    types <- traverse (\(_, said) -> maybe freshType (fmap snd . openSignature) said) params
    (lambdaBody', row) <- infer ops (bindParams params types env) lambdaBody
    (,)
      (node ann (TypeFun types row (typeOf lambdaBody')) types (Lambda params lambdaBody'))
      <$> freshRow
  App fn args -> inferApp ops env ann fn args
  -- The fields run left to right, as written, but the type sorts them, so
  -- @{x = 1, y = 2}@ and @{y = 2, x = 1}@ are the same record.
  Record fields -> do
    row <- freshRow
    typed <- traverse (inferField ops env row) fields
    let ty = TypeRecord (sortFields [(name, typeOf field) | (name, field) <- typed]) Nothing
    pure (node ann ty [] (Record typed), row)
  -- The base has every field written, at whatever type, and keeps the rest.
  -- A field written may change the type of the one it replaces, so the
  -- result says the new types and the base's tail.
  --
  -- A base already known to be a named record is the exception. The answer
  -- is that type again, so each field written keeps the type it replaces.
  -- A base whose type is not known yet gives a shape, as before.
  Spread base fields -> do
    row <- freshRow
    (base', baseRow) <- infer ops env base
    unifyRow (exprAnn base) baseRow row
    typed <- traverse (inferField ops env row) fields
    -- A base already known to be closed says which field it lacks.
    known <- shapeOf ann (typeOf base')
    case known of
      TypeRecord present Nothing
        | (missing : _) <- [name | (name, _) <- fields, name `notElem` map fst present] ->
            throwType (NoSuchField ann missing known)
      _ -> pure ()
    baseType <- zonkType (typeOf base')
    case (baseType, known) of
      (TypeNamed {}, TypeRecord present Nothing) -> do
        sequence_
          [ unify (typedSpan (exprAnn field)) held (typeOf field)
          | (name, field) <- typed,
            Just held <- [lookup name present]
          ]
        pure (node ann baseType [] (Spread base' typed), row)
      _ -> do
        replaced <- traverse (\(name, _) -> (,) name <$> freshType) fields
        tailVar <- freshTypeVar
        unify (exprAnn base) (TypeRecord (sortFields replaced) (Just tailVar)) (typeOf base')
        let ty = TypeRecord (sortFields [(name, typeOf field) | (name, field) <- typed]) (Just tailVar)
        pure (node ann ty [] (Spread base' typed), row)
  -- A closed record, so the record's type has to be known here. There is no
  -- row variable yet, which is why @\r -> r.x@ does not typecheck.
  -- Which variant a case belongs to is looked up, not inferred, because a
  -- closed variant cannot be worked out from one case.
  -- A declared case names its variant, so this is a value of the declared
  -- type, by its name. A case nothing declares is the only one known, and the
  -- rest is an open tail: two such sites then join into one variant, and a
  -- @match@ closes what they came to.
  -- A record type's name builds one, with every field written. Its type is
  -- the name, so it keeps the name from the start, the way a case does.
  -- Nothing after this sees the constructor: the tree it gives is the record.
  Variant name payload
    | Just info <- M.lookup name (declRecords ops) -> case exprBody payload of
        Record fields -> do
          (_, args) <- freshArgs (recordParams info)
          namedRecord ops env ann info args fields
        _ -> throwType (RecordNotWritten (exprAnn payload) (recordOwner info))
  Variant name payload -> case M.lookup name (declCases ops) of
    Nothing -> do
      (payload', row) <- infer ops env payload
      tailVar <- freshTypeVar
      let ty = TypeVariant [(name, typeOf payload')] (Just tailVar)
      pure (node ann ty [] (Variant name payload'), row)
    Just info -> do
      -- One fresh variable for each parameter. The payload is read with
      -- them, and the name carries them, so @Some 1@ is an @Option<Int>@
      -- and its @None@ carries a unit and not something else.
      (_, args) <- freshArgs (caseParams info)
      declaredCase ops env ann name info args payload
  -- Every arm answers the same type and runs in the same row. The resolve
  -- pass already checked that the arms are exactly the variant's cases.
  -- The arms say which variant this is, the same way a constructor does. So
  -- @\r -> match r with { Ok n -> ..; Err e -> .. }@ works, even though a
  -- closed variant cannot be worked out from the subject alone.
  Match subject arms -> do
    (subject', row) <- infer ops env subject
    (expected, cases) <- variantOfArms ops (exprAnn subject) arms
    unify (exprAnn subject) expected (typeOf subject')
    answer <- freshType
    typed <- traverse (inferArm ops env cases row answer) arms
    pure (node ann answer (map snd typed) (Match subject' (map fst typed)), row)
  -- A field read is what opens a record. Reading @r.x@ off something whose
  -- shape is not known says only that it is a record with an @x@, so
  -- @\r -> r.x@ has the type @{ x : a | b } -> a@.
  Field record name -> do
    (record', row) <- infer ops env record
    recordType' <- shapeOf ann (typeOf record')
    let found fieldType = pure (node ann fieldType [] (Field record' name), row)
        grow = do
          fieldType <- freshType
          tailVar <- freshTypeVar
          unify ann (TypeRecord [(name, fieldType)] (Just tailVar)) recordType'
          found fieldType
    case recordType' of
      TypeRecord fields _ | Just fieldType <- lookup name fields -> found fieldType
      -- A closed record names every field it has, so this is the one case
      -- that can say the field is not there.
      TypeRecord _ Nothing -> throwType (NoSuchField ann name recordType')
      -- Already a record and still open, so it grows the field.
      TypeRecord {} -> grow
      -- Nothing is known yet, so this is what makes it a record at all. A
      -- whole-number literal's variable is a number, so it is no record.
      TypeVar var -> do
        integral <- isIntegralVar var
        if integral then throwType (NotARecord ann name TypeInt) else grow
      other -> throwType (NotARecord ann name other)
  -- The operator decides what each operand takes and what comes back.
  Prim op operands -> do
    inferred <- traverse (infer ops env) operands
    -- An array operator's a is one type wherever its signature says it.
    element <- freshType
    let assign = M.singleton (TyVar "a") element
        ordering = op `elem` [PLess, PGreater, PLessEq, PGreaterEq]
        arithmetic = op `elem` [PAdd, PSub, PMul, PDiv, PMod]
        useClass
          | ordering = NumberOrders
          | op == PMod = NumberIntegral
          | otherwise = NumberArithmetic
        -- A type that can only be an int or an Int64, given where.
        integral at ty = do
          kind <- numberKind at ty
          case kind of
            NumberUnknown -> do
              known <- zonkType ty
              case known of
                TypeVar var -> markIntegral var
                _ -> pure ()
              addNumberUse (NumberUse at NumberIntegral known)
            _ | numberFits NumberIntegral kind -> pure ()
            _ -> unify at TypeInt ty
    -- What @+@ answers is what it was given, so it is decided here.
    overloaded <- case primOperandTypes op of
      -- @<@ and the rest order two ints, two floats or two characters, and
      -- @+@, @-@, @*@ and @/@ take two ints or two floats and give back the
      -- same. The two sides are one type. When it is not known yet, the use
      -- is kept, and a binding that would generalise it makes it an int.
      -- See 'NumberUse'.
      _
        | ordering || arithmetic,
          [left, right] <- operands,
          [(left', _), (right', _)] <- inferred -> do
            -- A side that cannot be a number is the one that is wrong.
            let refuse operand operand' = do
                  kind <- numberKind (exprAnn operand) (typeOf operand')
                  unless (numberFits useClass kind) $
                    unify (exprAnn operand) TypeInt (typeOf operand')
            refuse left left'
            refuse right right'
            unify (exprAnn right) (typeOf left') (typeOf right')
            -- An int or a float under a declared name answers the plain one.
            kind <- numberKind ann (typeOf left')
            known <- zonkType (typeOf left')
            case (kind, known) of
              (NumberUnknown, TypeVar var) -> do
                when (useClass == NumberIntegral) (markIntegral var)
                addNumberUse (NumberUse ann useClass known)
              (NumberUnknown, _) -> addNumberUse (NumberUse ann useClass known)
              _ -> pure ()
            pure $
              if not arithmetic
                then Nothing
                else Just $ case kind of
                  NumberFloat -> TypeFloat
                  NumberInt64 -> TypeInt64
                  NumberUnknown -> known
                  _ -> TypeInt
      -- @to_float@ takes an int or an Int64.
      _
        | op == PToFloat,
          [operand] <- operands,
          [(operand', _)] <- inferred ->
            Nothing <$ integral (exprAnn operand) (typeOf operand')
      -- @truncate@ answers an int or an Int64, whichever its use says.
      _
        | op == PTruncate,
          [operand] <- operands,
          [(operand', _)] <- inferred -> do
            unify (exprAnn operand) TypeFloat (typeOf operand')
            var <- freshTypeVar
            markIntegral var
            addNumberUse (NumberUse ann NumberIntegral (TypeVar var))
            pure (Just (TypeVar var))
      -- @take@ and @drop@ cut a string or an array, and give back the same.
      -- An array is told by what is known of the first operand here; when
      -- nothing is, it is a string, as it always was.
      _
        | op == PTake || op == PDrop,
          [held, count] <- operands,
          [(held', _), (count', _)] <- inferred -> do
            unify (exprAnn count) TypeInt (typeOf count')
            known <- zonkType (typeOf held')
            case known of
              TypeArray _ -> pure (Just known)
              _ -> Nothing <$ unify (exprAnn held) TypeString known
      -- The operator names the type of each operand, in order.
      Just surfaces ->
        Nothing
          <$ sequence_
            [ do
                wanted <- fromSurface assign surface
                unify (exprAnn operand) wanted (typeOf operand')
            | (surface, operand, (operand', _)) <- zip3 surfaces operands inferred
            ]
      -- Every value an array is written with is one type.
      Nothing
        | op == PArray ->
            Nothing
              <$ sequence_
                [ unify (exprAnn operand) element (typeOf operand')
                | (operand, (operand', _)) <- zip operands inferred
                ]
      -- @==@ takes the type it is given, so the operands match each other.
      -- Which type that is has to be known here, the way a field read has to
      -- know its record.
      --
      -- A type with a variable still in it is Eq of those variables, which
      -- a binding around it may claim, so a generic function can compare.
      Nothing -> case (operands, inferred) of
        ([_, right], [(left', _), (right', _)]) -> do
          unify (exprAnn right) (typeOf left') (typeOf right')
          Nothing <$ compareAt ann UseCompare (typeOf left')
        _ -> pure Nothing
    row <- freshRow
    traverse_ (\(_, operandRow) -> unifyRow ann operandRow row) inferred
    result <- maybe (fromSurface assign (primResultType op)) pure overloaded
    pure (node ann result [] (Prim op (map fst inferred)), row)
  -- One branch runs, but either may, so both share a type and a row.
  If condition this that -> do
    (condition', conditionRow) <- infer ops env condition
    unify (exprAnn condition) TypeBool (typeOf condition')
    (this', thisRow) <- infer ops env this
    (that', thatRow) <- checkAgainst ops env (typeOf this') that
    if noElse that
      then catchType (unify (exprAnn this) TypeUnit (typeOf this')) $ \case
        TypeMismatch {} -> zonkType (typeOf this') >>= throwType . IfWithoutElse (exprAnn this)
        other -> throwType other
      else unify (exprAnn that) (typeOf this') (typeOf that')
    row <- freshRow
    unifyRow ann conditionRow row
    unifyRow ann thisRow row
    unifyRow ann thatRow row
    pure (node ann (typeOf this') [] (If condition' this' that'), row)
  -- A signature goes in before the body is read, so what it says about the
  -- parameters is known inside it.
  Let identifier said bound letBody -> do
    (bound', boundRow, scheme) <- inferBinding ops env (identifier, exprAnn bound) said bound
    (letBody', row) <- infer ops (M.insert identifier scheme env) letBody
    unifyRow ann boundRow row
    pure
      ( node ann (typeOf letBody') [typeOf bound'] (Let identifier said bound' letBody'),
        row
      )
  -- The label comes from the declaration, not from the field the parser
  -- filled in. Both read the same table, and this way the row and the
  -- signature cannot disagree.
  -- The binders are each function and then its parameter, in the order the
  -- group was written.
  LetRec group letBody -> do
    (typed, binders, schemes) <- inferGroup ops env group
    let outer =
          foldr
            (\(b, scheme) -> M.insert (rbName b) scheme)
            env
            (zip group schemes)
    (letBody', row) <- infer ops outer letBody
    pure (node ann (typeOf letBody') binders (LetRec typed letBody'), row)
  Perform effect operation arg -> case M.lookup operation (declOps ops) of
    Nothing -> throwType (UnknownOperation ann operation)
    Just info -> do
      -- One fresh variable for each parameter of the effect. They go into the
      -- row beside the label, so two performs of one effect in one row have
      -- to agree on them and the handler sees what they settled on.
      (assign, args) <- freshArgs (oiParams info)
      (own, param, result) <- instantiateOp (const freshType) assign info
      (arg', argRow) <- checkAgainst ops env param arg
      unify (exprAnn arg) param (typeOf arg')
      -- equal compares what it is given, so it has to know what that is
      -- where it is written, the way == does. Only the test harness
      -- compares, but it can only compare what == can.
      when (oiEffect info == edName testEffect && operation == Operation "equal") $
        for_ own (compareAt ann UseEqual)
      row <- freshRow
      unifyRow ann argRow row
      -- The row must carry the effect's label. An open tail grows to take it.
      _ <- rewriteRow ann (oiEffect info) args row
      pure (node ann result [] (Perform effect operation arg'), row)
  Handle handleBody handler -> inferHandle ops env ann handler handleBody

-- | Look under any names until a shape appears.
--
-- A type that mentions itself is guarded, so its name stands for a record or
-- a variant and one step is enough. An unguarded one never gets here: the
-- parser rejects it.
shapeOf :: Span -> Type -> Infer Type
shapeOf ann ty = do
  ty' <- zonkType ty
  case ty' of
    TypeNamed name args -> do
      found <- unfold name args
      maybe (throwType (UnknownType ann name)) (shapeOf ann) found
    other -> pure other

-- | What @==@ compares.
--
-- A scalar is one word at runtime, or a string. A record and a variant are
-- walked: every field and every case has to be comparable too, and the
-- machines each turn their own value into a 'Compared' so that what the walk
-- means is written once.
--
-- Three things are refused, and all three for the same reason. A function
-- has no answer any machine can give. A type still unknown does not say what
-- to walk. A record or a variant still __open__ does not say what it holds,
-- so the walk would not know what it had missed.
--
-- A type that mentions itself is fine, and meeting a name twice stops the
-- search rather than failing it. The value being walked is finite, so the
-- walk ends even though the type does not.
-- | What @==@ needs of a type: 'Nothing' when it cannot compare one at all,
-- or the variables still in it, each of which has to be a type it can.
comparableNeeds :: Span -> Type -> Infer (Maybe [TypeVarId])
comparableNeeds ann = go mempty
  where
    go seen ty = do
      ty' <- zonkType ty
      case ty' of
        TypeInt -> pure (Just [])
        TypeBool -> pure (Just [])
        TypeString -> pure (Just [])
        TypeChar -> pure (Just [])
        TypeFloat -> pure (Just [])
        TypeInt64 -> pure (Just [])
        TypeUnit -> pure (Just [])
        TypeVar v -> pure (Just [v])
        TypeRecord fields Nothing -> fmap concat . sequence <$> traverse (go seen . snd) fields
        TypeVariant cases Nothing -> fmap concat . sequence <$> traverse (go seen . snd) cases
        -- Two arrays are equal when they hold equal values in the same order.
        TypeArray held -> go seen held
        TypeNamed name args
          | name `S.member` seen -> pure (Just [])
          | otherwise -> do
              found <- unfold name args
              maybe (throwType (UnknownType ann name)) (go (S.insert name seen)) found
        _ -> pure Nothing

-- | @==@, or @equal@, at a type: refused here when it can never compare
-- one, and kept as an @Eq@ while a variable is still in it.
compareAt :: Span -> Use -> Type -> Infer ()
compareAt ann use ty = do
  needs <- comparableNeeds ann ty
  case needs of
    Nothing -> refuseCompare ann use ty
    Just [] -> pure ()
    Just _ -> do
      _ <- addPending $ \n ->
        Pending
          { pendingId = n,
            pendingSpan = ann,
            pendingUse = use,
            pendingClass = cdName eqClass,
            pendingType = ty,
            pendingInstances = mempty,
            pendingInScope = mempty
          }
      pure ()

-- | The error for a comparison that cannot be made, the way the operator
-- or the operation says it.
refuseCompare :: Span -> Use -> Type -> Infer a
refuseCompare ann use ty = do
  shape <- shapeOf ann ty
  case use of
    UseEqual -> throwType (EqualNotComparable ann shape)
    _ -> throwType (NotComparable ann shape)

-- | The type a match takes, from the case its first arm names, and what each
-- case of it carries.
variantOfArms :: Decls -> Span -> [Arm (Expr Span)] -> Infer (Type, [(Label, Type)])
variantOfArms ops ann arms = case arms of
  [] -> throwType (NotAVariant ann TypeUnit)
  (first : _) -> case M.lookup (armCase first) (declCases ops) of
    -- No declaration says what the whole variant is, so the arms do. It is
    -- closed, because a match has to cover every case it can be given.
    Nothing -> do
      built <- traverse (\arm -> (,) (armCase arm) <$> freshType) arms
      pure (TypeVariant (sortFields built) Nothing, built)
    -- A declared case names its type, so the subject is that type.
    Just info -> do
      (_, args) <- freshArgs (caseParams info)
      whole <- zip (map fst (caseSiblings info)) <$> fromDeclared (caseOwner info) args (map snd (caseSiblings info))
      pure (TypeNamed (caseOwner info) args, whole)

-- | One fresh type variable for each parameter of a declaration, as a map
-- and in order. 'fromSurface' wants the map, and a name or a row label
-- wants the order.
freshArgs :: [TyVar] -> Infer (M.Map TyVar Type, [Type])
freshArgs params = do
  pairs <- traverse (\param -> (,) param <$> fresh param) params
  pure (M.fromList pairs, map snd pairs)
  where
    fresh param
      | isHiddenRow param = TypeRow <$> freshRow
      | otherwise = freshType

-- | One arm of a match. It binds the case's payload and answers the type
-- every arm answers. The payload's type comes back beside it, because the
-- match is what records it.
inferArm ::
  Decls ->
  TypeEnv ->
  [(Label, Type)] ->
  Row ->
  Type ->
  Arm (Expr Span) ->
  Infer (Arm (Expr Typed), Type)
inferArm ops env cases row answer arm = case lookup (armCase arm) cases of
  Nothing -> throwType (UnknownCase (exprAnn (armBody arm)) (armCase arm))
  Just carries -> do
    let bound = M.insert (armBind arm) (mono carries) env
    (armBody', armRow) <- checkAgainst ops bound answer (armBody arm)
    unify (exprAnn (armBody arm)) answer (typeOf armBody')
    unifyRow (exprAnn (armBody arm)) armRow row
    pure (arm {armBody = armBody'}, carries)

-- | A record built by the name of its type, with these arguments: fresh
-- ones where it is written by name, and the ones the place it goes says
-- where a literal is checked against the type. Each field is checked
-- against what the declaration says it holds.
namedRecord :: Decls -> TypeEnv -> Span -> RecordInfo -> [Type] -> [(Label, Expr Span)] -> Infer (Expr Typed, Row)
namedRecord ops env ann info args fields = do
  row <- freshRow
  declared <- zip (map fst (recordFields info)) <$> fromDeclared (recordOwner info) args (map snd (recordFields info))
  typed <- traverse (\field -> checkField ops env row (lookup (fst field) declared) field) fields
  let ty = TypeNamed (recordOwner info) args
  -- Say which field, rather than two records that do not match.
  case [f | (f, _) <- declared, f `notElem` map fst fields] of
    (missing : _) -> throwType (MissingField ann ty missing)
    [] -> pure ()
  case [(f, e) | (f, e) <- fields, f `notElem` map fst declared] of
    ((extra, e) : _) -> throwType (NoSuchField (exprAnn e) extra ty)
    [] -> pure ()
  let written = TypeRecord (sortFields [(f, typeOf e) | (f, e) <- typed]) Nothing
  unify ann (TypeRecord (sortFields declared) Nothing) written
  pure (node ann ty [] (Record typed), row)

-- | A declared case with these arguments for its type's parameters. The
-- payload is checked against what the case carries.
declaredCase :: Decls -> TypeEnv -> Span -> Label -> CaseInfo -> [Type] -> Expr Span -> Infer (Expr Typed, Row)
declaredCase ops env ann name info args payload = do
  expected <- maybe TypeUnit fst . uncons <$> fromDeclared (caseOwner info) args [casePayload info]
  (payload', row) <- checkAgainst ops env expected payload
  unify (exprAnn payload) expected (typeOf payload')
  pure (node ann (TypeNamed (caseOwner info) args) [] (Variant name payload'), row)

-- | One field of a record, checked against a type when one is known.
checkField ::
  Decls -> TypeEnv -> Row -> Maybe Type -> (Label, Expr Span) -> Infer (Label, Expr Typed)
checkField ops env row expected (name, expr) = do
  (expr', fieldRow) <- maybe (infer ops env expr) (\ty -> checkAgainst ops env ty expr) expected
  unifyRow (exprAnn expr) fieldRow row
  pure (name, expr')

-- | One field of a record, in the row the whole record runs in.
inferField ::
  Decls -> TypeEnv -> Row -> (Label, Expr Span) -> Infer (Label, Expr Typed)
inferField ops env row (name, expr) = do
  (expr', fieldRow) <- infer ops env expr
  unifyRow (exprAnn expr) fieldRow row
  pure (name, expr')

-- | Check what a binding inferred against what it said.
--
-- Each variable the signature wrote becomes one fresh variable, shared
-- everywhere the signature writes that name, and the two types are unified.
-- So the signature says the shape, and the arrows in it say nothing about
-- effects: a written arrow carries a fresh open row, the way an operation's
-- does.
--
-- Unifying on its own would let a signature say more than its body gives:
-- @let f : a -> a = \\x -> x + 1@ would pass with @a@ solved to @int@. So
-- every written variable has to still be an unsolved variable afterwards, and
-- a different one from the others, and one the scope around it has not
-- already fixed.
--
-- That check reads what is solved where the binding is. A binding whose value
-- is not generalised can still have a variable settled by a later use, and
-- nothing says so there.
-- | What a signature says, as an inference type, with one fresh variable for
-- each variable it wrote. The assignment goes to 'closeSignature', which is
-- what checks those variables afterwards.
openSignature :: Ty -> Infer (M.Map TyVar Type, Type)
openSignature said = do
  assign <- traverse (const freshType) (M.fromSet (const ()) (surfaceVars said))
  (,) assign <$> fromSurface assign said

-- | 'openSignature' for an instance's method. See 'fromMethod'.
openMethod :: Ty -> Infer (M.Map TyVar Type, Type)
openMethod said = do
  assign <- traverse (const freshType) (M.fromSet (const ()) (surfaceVars said))
  (,) assign <$> fromMethod assign said

-- | Unify what the binding said with what its body gives, then check the
-- variables it wrote.
closeSignature :: TypeEnv -> Span -> M.Map TyVar Type -> Type -> Type -> Infer ()
closeSignature env ann assign declared inferred = do
  unify ann declared inferred
  solved <- traverse zonkType assign
  held <- envTypeFree env
  -- A variable a number use still holds becomes an int, so it is not as
  -- general as a written variable.
  uses <- takeNumberUses
  putNumberUses uses
  numbered <- foldMap typeFree <$> traverse (zonkType . numberType) uses
  foldM_ (check held numbered) mempty (M.toList solved)
  where
    check held numbered seen (wrote, got) = case got of
      TypeVar var -> do
        integral <- isIntegralVar var
        if integral || var `S.member` numbered
          then throwType (SignatureTooGeneral ann wrote TypeInt)
          else
            if var `S.member` seen || var `S.member` held
              then throwType (SignatureVariableTied ann wrote)
              else pure (S.insert var seen)
      other -> throwType (SignatureTooGeneral ann wrote other)

-- | What a @let@ binds: the bound expression typed, the row binding it
-- runs in, and the scheme the name gets.
inferBinding ::
  Decls -> TypeEnv -> (Identifier, Span) -> Maybe Ty -> Expr Span -> Infer (Expr Typed, Row, Scheme)
inferBinding ops env key said bound = do
  (bound', boundRow, opened) <- case said of
    Nothing -> (\(b, r) -> (b, r, Nothing)) <$> infer ops env bound
    Just written -> do
      (assign, declared) <- openSignature written
      (bound', boundRow) <- checkAgainst ops env declared bound
      closeSignature env (exprAnn bound) assign declared (typeOf bound')
      pure (bound', boundRow, Just (assign, written))
  -- Generalise values only. That is the syntactic value restriction.
  scheme <-
    if isValue bound
      then do
        scheme <- generalise env (typeOf bound')
        constraints <- claimFor ops [key] [scheme] [opened]
        pure scheme {schemeConstraints = constraints}
      else pure (mono (typeOf bound'))
  pure (bound', boundRow, scheme)

-- | The uses inside a binding, or a group, whose type is one of the
-- variables it quantifies. Each class and variable becomes a dictionary
-- the binding takes, and a constraint of its scheme. Every binding of a
-- group takes the same ones, because they call each other with them.
--
-- A binding with a signature takes what the signature writes, in that
-- order, and the signature has to write every one its body needs. Each
-- signature comes with what 'openSignature' made of each variable it
-- wrote.
claimFor :: Decls -> [(Identifier, Span)] -> [Scheme] -> [Maybe (M.Map TyVar Type, Ty)] -> Infer [(TyName, TypeVarId)]
claimFor ops keys schemes said = do
  let vars = S.fromList (concatMap schemeTypeVars schemes)
  reduceFor ops vars
  claimed <- claimPending vars
  writtenAll <- for (zip keys said) $ \(key, signature) -> case signature of
    Nothing -> pure Nothing
    Just (assign, written) -> do
      pairs <- for (constraintsOf written) $ \(cls, w) -> do
        ty <- zonkType (M.findWithDefault TypeUnit w assign)
        pure (cls, w, ty)
      -- One the signature writes, or one a class it writes has above it.
      for_ claimed $ \(_, cls, v) ->
        unless (any (\(c, _, ty) -> ty == TypeVar v && (c == cls || isJust (superPath ops c cls))) pairs) $ do
          let spelled = [w | (w, ty) <- M.toList assign, ty == TypeVar v]
          solved <- traverse zonkType assign
          let named = case [w | (w, ty) <- M.toList solved, ty == TypeVar v] <> spelled of
                (w : _) -> w
                [] -> TyVar "a"
          throwType (SignatureMissesConstraint (snd key) (fst key) cls named)
      pure (Just [(cls, v) | (cls, _, TypeVar v) <- pairs])
  params <- case [w | Just w <- writtenAll] of
    -- The first signature says the order, and every dictionary it writes
    -- is taken, used or not.
    (order : _) ->
      for order $ \(cls, v) -> case [name | (name, c, v') <- claimed, c == cls, v' == v] of
        (name : _) -> pure (name, cls, v)
        [] -> (\n -> (Identifier (T.pack ("$dict" <> show n)), cls, v)) <$> freshTypeVar'
    -- With no signature, one another has above it is not taken.
    [] -> pure [one | one@(_, cls, v) <- claimed, not (any (\(_, c, v') -> v' == v && c /= cls && isJust (superPath ops c cls)) claimed)]
  -- What is claimed and not taken is read from one that is.
  for_ claimed $ \(name, cls, v) ->
    unless (any (\(n, _, _) -> n == name) params) $
      case [(p, c, path) | (p, c, v') <- params, v' == v, Just path <- [superPath ops c cls]] of
        (via : _) -> recordVia name via
        [] -> pure ()
  unless (null params) $ do
    let at = case keys of
          ((_, span') : _) -> span'
          [] -> Span 0 0
    for_ schemes $ \scheme ->
      for_ params $ \(_, cls, v) ->
        unless (v `elem` schemeTypeVars scheme) $
          throwType (AmbiguousConstraint at cls)
    -- Nothing is passed for Eq: the machines compare by looking.
    for_ keys (`recordTakes` [one | one@(_, cls, _) <- params, cls /= cdName eqClass])
  pure [(cls, v) | (_, cls, v) <- params]
  where
    freshTypeVar' = (\(TypeVarId n) -> n) <$> freshTypeVar

-- | The constraints a signature writes.
constraintsOf :: Ty -> [(TyName, TyVar)]
constraintsOf = \case
  TConstrained _ constraints -> constraints
  _ -> []

-- | What a @let rec@ group binds: the bindings typed, the types of the
-- names they bind, each function and then its parameter, and the scheme
-- each name gets outside the group.
inferGroup ::
  Decls ->
  TypeEnv ->
  [RecBinding (Expr Span)] ->
  Infer ([RecBinding (Expr Typed)], [Type], [Scheme])
inferGroup ops env group = do
  -- One arrow for each binding, and every name in scope in every body.
  -- That is what makes the group mutual rather than a run of separate
  -- bindings.
  arrows <- traverse (recArrow . length . rbParams) group
  let known =
        foldr
          (\(b, (_, _, _, self)) -> M.insert (rbName b) (mono self))
          env
          (zip group arrows)
  typedSaid <- for (zip group arrows) $ \(b, (paramTypes, lambdaRow, resultType, self)) -> do
    let at = exprAnn (rbBody b)
    -- A signature goes in before the body is read, so the parameter and the
    -- result are known inside it. The arrow is ours, so unifying is all it
    -- takes; a plain @let@ has to peel the lambdas by hand instead.
    -- An instance's method is checked against its class's signature, with
    -- one row for every arrow, the way each use of it reads that signature.
    let opening
          | isInstanceBinding (rbName b) = openMethod
          | otherwise = openSignature
    said <- traverse opening (rbSignature b)
    for_ said $ \(_, declared) -> unify at declared self
    let inner = bindParams [(param, ()) | param <- rbParams b] paramTypes known
    (body', bodyRow) <- case said of
      Nothing -> infer ops inner (rbBody b)
      Just _ -> checkAgainst ops inner resultType (rbBody b)
    unify at resultType (typeOf body')
    unifyRow at lambdaRow bodyRow
    for_ said $ \(assign, declared) -> closeSignature env at assign declared self
    pure (b {rbBody = body'}, (\(assign, _) written -> (assign, written)) <$> said <*> rbSignature b)
  -- Recursion is monomorphic inside the group and general outside it, so
  -- every binding is generalised only once every body has been read.
  let typed = map fst typedSaid
  general <- traverse (\(_, _, _, self) -> generalise env self) arrows
  constraints <- claimFor ops [(rbName b, exprAnn (rbBody b)) | b <- group] general (map snd typedSaid)
  let schemes = [scheme {schemeConstraints = constraints} | scheme <- general]
  for_ (zip group arrows) $ \(b, (_, _, _, self)) ->
    when (isInstanceBinding (rbName b)) (pureMethod (exprAnn (rbBody b)) (rbName b) self)
  pure (typed, concat [self : paramTypes | (paramTypes, _, _, self) <- arrows], schemes)
  where
    recArrow n = do
      paramTypes <- replicateM n freshType
      resultType <- freshType
      lambdaRow <- freshRow
      pure (paramTypes, lambdaRow, resultType, TypeFun paramTypes lambdaRow resultType)

-- | Whether a binding holds a method of an instance. Only those have an @\@@
-- in their names.
isInstanceBinding :: Identifier -> Bool
isInstanceBinding (Identifier n) = T.elem '@' n

-- | An instance's method performs nothing: every arrow of its type has a
-- row that is only a variable. A use of a method has the class's type, so
-- an effect here would go nowhere.
pureMethod :: Span -> Identifier -> Type -> Infer ()
pureMethod ann held ty = do
  ty' <- zonkType ty
  go ty'
  where
    go = \case
      TypeFun from row to -> do
        row' <- zonkRow row
        case row' of
          RowExtend {} -> throwType (MethodPerforms ann held row')
          _ -> mapM_ go from >> go to
      _ -> pure ()

-- | What serves each use that needs an instance. The uses written in the
-- tree, by where each is; what serves each use, by its number; what each
-- use needs, a class at a type; and what every binding with a constraint
-- takes.
data Plan = Plan
  { -- | By where each is and the name written there: one place can hold
    -- several, the way an instance's dictionary does.
    planUses :: M.Map (Span, Identifier) [(Use, Int)],
    planServed :: M.Map Int Served,
    planNeeds :: M.Map Int (TyName, Type),
    planTakes :: Takes,
    -- | A dictionary read from another a binding takes, by its name.
    planVia :: M.Map Identifier (Identifier, TyName, [TyName])
  }

data Served
  = -- | An instance's binding, its method or its dictionary, given what
    -- its context needs: each the use that serves it.
    ByInstance Identifier [Int]
  | -- | The dictionary a binding around the use takes, by its parameter.
    ByParameter Identifier

-- | The instance for a use's type, if it has one in scope: its binding,
-- and what its context needs at this type. A type that only renames
-- another is looked under.
instanceFor :: Decls -> Pending -> Infer (Maybe (Identifier, [(TyName, Type)]))
instanceFor ops p = do
  found <- headOf (pendingType p)
  case found of
    Nothing -> pure Nothing
    Just (written, args) -> case M.lookup (instanceHead written) (pendingInstances p) of
      Just held | held `S.member` pendingInScope p -> do
        let (params, context) = M.findWithDefault ([], []) (pendingClass p, instanceHead written) (declContexts ops)
            at = M.fromList (zip params args)
        pure (Just (held, [(cls, M.findWithDefault TypeUnit v at) | (cls, v) <- context]))
      _ -> do
        ty <- zonkType (pendingType p)
        throwType (NoInstance (pendingSpan p) (pendingClass p) (usedName (pendingUse p)) ty)
  where
    headOf ty = do
      ty' <- zonkType ty
      case ty' of
        TypeInt -> pure (Just (TInt, []))
        TypeBool -> pure (Just (TBool, []))
        TypeString -> pure (Just (TString, []))
        TypeChar -> pure (Just (TChar, []))
        TypeFloat -> pure (Just (TFloat, []))
        TypeInt64 -> pure (Just (TInt64, []))
        TypeUnit -> pure (Just (TUnit, []))
        TypeArray held -> pure (Just (TArray TUnit, [held]))
        -- Array with its argument left off: Functor Array.
        TypeNamed name [] | name == arrayName -> pure (Just (TNamed name [], []))
        TypeNamed name args -> do
          declared <- declaredType name
          case declared of
            Just (_, TRecord _) -> pure (Just (TNamed name [], args))
            Just (_, TVariant _) -> pure (Just (TNamed name [], args))
            _ -> unfold name args >>= maybe (pure Nothing) headOf
        _ -> pure Nothing

-- | The name a message gives a use.
usedName :: Use -> Identifier
usedName = \case
  UseMethod m -> m
  UseArgument name _ -> name
  UseContext name -> name
  UseCompare -> Identifier "=="
  UseEqual -> Identifier "equal"
  UseSuper _ -> Identifier "$super"
  UseOwn m _ -> m

-- | Serve a use by the instance for its type, and keep a use for each
-- thing that instance's context needs, which comes back to be served in
-- turn. 'Nothing' when nothing says the type yet.
reduceUse :: Decls -> Pending -> Infer (Maybe [Pending])
reduceUse _ p
  -- Eq has no instance anyone wrote: a type is one when == can walk it,
  -- given that each variable in it is.
  | pendingClass p == cdName eqClass = do
      ty <- zonkType (pendingType p)
      needs <- comparableNeeds (pendingSpan p) ty
      case (ty, needs) of
        (TypeVar _, _) -> pure Nothing
        (_, Nothing) -> refuseCompare (pendingSpan p) (pendingUse p) ty
        (_, Just vars) -> do
          subs <- for (nub vars) $ \v ->
            registerPending $ \n -> p {pendingId = n, pendingType = TypeVar v}
          recordReduced (pendingId p) (Identifier "==") (map pendingId subs)
          pure (Just subs)
reduceUse ops p = do
  found <- instanceFor ops p
  case found of
    Nothing -> pure Nothing
    Just (held, needs) -> do
      subs <- for needs $ \(cls, ty) ->
        registerPending $ \n ->
          Pending
            { pendingId = n,
              pendingSpan = pendingSpan p,
              pendingUse = UseContext (usedName (pendingUse p)),
              pendingClass = cls,
              pendingType = ty,
              pendingInstances = M.findWithDefault mempty cls (declDictionaries ops),
              pendingInScope = pendingInScope p
            }
      recordReduced (pendingId p) held (map pendingId subs)
      pure (Just subs)

-- | Before a binding claims the uses on its own variables, a use whose type
-- has one of them inside it is served by the instance for its type, so
-- @show@ at @List<a>@ needs @Show a@, which the binding can claim. That is
-- what lets a binding with a constraint use an instance with a context.
reduceFor :: Decls -> S.Set TypeVarId -> Infer ()
reduceFor ops vars = do
  kept <- takePending
  rest <- concat <$> traverse step kept
  putPending rest
  where
    step p = do
      ty <- zonkType (pendingType p)
      case ty of
        TypeVar _ -> pure [p]
        _
          | S.null (typeFree ty `S.intersection` vars) -> pure [p]
          | otherwise -> do
              subs <- reduceUse ops p
              maybe (pure [p]) (fmap concat . traverse step) subs

-- | Settle every use kept so far. A use a binding claimed is served by that
-- binding's dictionary. Any other has to have its type known by now, and an
-- instance in scope for it, and so does everything that instance needs.
planDictionaries :: Decls -> Infer Plan
planDictionaries ops = do
  -- What no binding settled is an int.
  settleNumbers (const True)
  pending <- takePending
  traverse_ settle pending
  claimed <- takeClaimed
  reduced <- takeReduced
  taken <- takeTakes
  via <- takeVia
  let served =
        M.fromList ([(pendingId p, ByParameter d) | (p, d) <- claimed] <> [(n, ByInstance held subs) | (n, (held, subs)) <- M.toList reduced])
  every <- traverse (\n -> (,) n <$> pendingById n) (M.keys served)
  let known = [(n, p) | (n, Just p) <- every]
  pure
    Plan
      { planUses =
          M.fromListWith
            (<>)
            [((pendingSpan p, writtenAs (pendingUse p)), [(pendingUse p, n)]) | (n, p) <- known, isWritten (pendingUse p)],
        planServed = served,
        planNeeds = M.fromList [(n, (pendingClass p, pendingType p)) | (n, p) <- known],
        planTakes = taken,
        planVia = via
      }
  where
    settle p = do
      subs <- reduceUse ops p
      case subs of
        Just more -> traverse_ settle more
        Nothing -> do
          ty <- zonkType (pendingType p)
          if pendingClass p == cdName eqClass
            then refuseCompare (pendingSpan p) (pendingUse p) ty
            else throwType (MethodNeedsKnownType (pendingSpan p) (usedName (pendingUse p)) ty)
    writtenAs = \case
      UseSuper name -> name
      other -> usedName other
    -- Only these are rewritten in the tree. == stays the operator it is.
    isWritten = \case
      UseMethod _ -> True
      UseArgument _ _ -> True
      UseSuper _ -> True
      UseOwn _ _ -> True
      _ -> False

-- | Put the dictionaries in, once a tree is typed: the tree everything after
-- the typechecker sees has records, lambdas and calls, and no class.
--
-- A binding with a constraint takes a lambda for each dictionary, in front
-- of its own parameters, so a recursive one passes them on unchanged and
-- the simplifier can make a copy of it for a dictionary it knows. A use of
-- a method becomes its instance's binding, or a field of a dictionary
-- taken. A use of a binding with a constraint is given a dictionary for
-- each. Inside a recursive group, a call of the group gives it the
-- group's own.
elaborate :: Decls -> Expr Typed -> Infer (Expr Typed)
elaborate ops tree = do
  plan <- planDictionaries ops
  elaborateWith ops plan mempty tree

-- | The names a recursive group's bodies call it by, each with the
-- dictionaries it takes.
type Members = M.Map Identifier [(Identifier, TyName, TypeVarId)]

elaborateWith :: Decls -> Plan -> Members -> Expr Typed -> Infer (Expr Typed)
elaborateWith ops plan members (Expr ann body) = case body of
  Var name -> useOf ops plan members ann name
  Lambda params inner -> Expr ann . Lambda params <$> go (foldr (M.delete . fst) members params) inner
  Let name said bound rest -> do
    bound' <- elaborateBinding ops plan members (name, typedSpan (exprAnn bound)) bound
    rest' <- go (M.delete name members) rest
    pure (Expr ann {typedBinders = [typeOf bound']} (Let name said bound' rest'))
  LetRec group rest -> do
    let inner = foldr (M.delete . rbName) members group
    (group', binders) <- elaborateGroup ops plan inner group (typedBinders ann)
    rest' <- go inner rest
    pure (Expr ann {typedBinders = binders} (LetRec group' rest'))
  Match subject arms -> do
    subject' <- go members subject
    arms' <- traverse (\arm -> (\b -> arm {armBody = b}) <$> go (M.delete (armBind arm) members) (armBody arm)) arms
    pure (Expr ann (Match subject' arms'))
  Handle handled handler -> do
    handled' <- go members handled
    let around = maybe members (\(held, _) -> M.delete held members) (hState handler)
    state' <- traverse (traverse (go members)) (hState handler)
    return' <- traverse (\(x, e) -> (,) x <$> go (M.delete x around) e) (hReturn handler)
    clauses <-
      traverse
        (\c -> (\b -> c {cBody = b}) <$> go (M.delete (cParam c) (M.delete (cContinuation c) around)) (cBody c))
        (hClauses handler)
    pure (Expr ann (Handle handled' handler {hState = state', hReturn = return', hClauses = clauses}))
  other -> Expr ann <$> traverse (go members) other
  where
    go = elaborateWith ops plan

-- | One binding's bound expression, with a lambda for each dictionary it
-- takes in front.
elaborateBinding :: Decls -> Plan -> Members -> (Identifier, Span) -> Expr Typed -> Infer (Expr Typed)
elaborateBinding ops plan members key bound = do
  bound' <- elaborateWith ops plan members bound
  case M.lookup key (planTakes plan) of
    Nothing -> pure bound'
    Just params -> foldrM (takeOne ops (typedSpan (exprAnn bound))) bound' params

-- | A group's bindings, each taking the group's dictionaries before its
-- own parameters, and the types the group binds: each function, then its
-- parameters. A binding takes the first dictionary as its parameter, and
-- answers a lambda for each of the rest, around the function as it was.
elaborateGroup ::
  Decls ->
  Plan ->
  Members ->
  [RecBinding (Expr Typed)] ->
  [Type] ->
  Infer ([RecBinding (Expr Typed)], [Type])
elaborateGroup ops plan members group binders = case group of
  (first : _)
    | Just params@((d1, cls1, v1) : rest) <- M.lookup (rbName first, typedSpan (exprAnn (rbBody first))) (planTakes plan) -> do
        let inside = foldr (\b -> M.insert (rbName b) params) members group
            chunks = chunksOf (map (length . rbParams) group) binders
        built <- for (zip group chunks) $ \(b, (self, paramTypes)) -> do
          body <- elaborateWith ops plan inside (rbBody b)
          let at = typedSpan (exprAnn body)
          -- The function as it was, given its own parameters, behind the
          -- dictionaries after the first.
          let own = Expr (Typed at self paramTypes) (Lambda [(param, Nothing) | param <- rbParams b] body)
          wrapped <- foldrM (takeOne ops at) own rest
          firstType <- dictionaryType ops cls1 (TypeVar v1)
          ty <- foldrM (\(_, cls, v) acc -> (\d -> TypeFun [d] RowEmpty acc) <$> dictionaryType ops cls (TypeVar v)) self params
          pure (b {rbParams = [d1], rbBody = wrapped}, [ty, firstType])
        pure (map fst built, concatMap snd built)
  _ -> do
    let inside = foldr (M.delete . rbName) members group
    built <- traverse (\b -> (\body -> b {rbBody = body}) <$> elaborateWith ops plan inside (rbBody b)) group
    pure (built, binders)
  where
    -- Each binding's function, then its parameters.
    chunksOf (n : ns) (self : more) = (self, take n more) : chunksOf ns (drop n more)
    chunksOf _ _ = []

-- | A lambda for one dictionary, around what a binding binds.
takeOne :: Decls -> Span -> (Identifier, TyName, TypeVarId) -> Expr Typed -> Infer (Expr Typed)
takeOne ops at (param, cls, v) inner = do
  d <- dictionaryType ops cls (TypeVar v)
  pure (Expr (Typed at (TypeFun [d] RowEmpty (typeOf inner)) [d]) (Lambda [(param, Nothing)] inner))

-- | The uses one place in the source made, once. A @_@ arm is copied for
-- each case it covers, with the same spans, so a use in it is found once
-- for each copy. The arm binds nothing its body can read, so every copy
-- has the same types, and the first copy's uses serve them all.
copiesOnce :: [(Use, Int)] -> [(Use, Int)]
copiesOnce = nubBy (\a b -> fst a == fst b) . sortOn snd

-- | A use of a name: a method becomes what serves it, and a binding with
-- constraints, or a member of the group around it, is given its
-- dictionaries.
useOf :: Decls -> Plan -> Members -> Typed -> Identifier -> Infer (Expr Typed)
useOf ops plan members ann name = case copiesOnce (M.findWithDefault [] (typedSpan ann, name) (planUses plan)) of
  uses
    | [(method, n)] <- [(m, n) | (UseMethod m, n) <- uses] -> do
        -- What the method's own constraints need, in their order, given
        -- after what serves the method.
        own <- traverse (dictionaryFor ops plan) (passed plan (map snd (sortOn fst [(i, k) | (UseOwn _ i, k) <- uses])))
        let wanting = foldr (takes . typeOf) (typedType ann) own
        served <- case M.lookup n (planServed plan) of
          Just (ByInstance held subs) -> do
            given <- traverse (dictionaryFor ops plan) (passed plan subs)
            pure (Just (foldl apply (Expr ann {typedSpan = unwritten, typedType = foldr (takes . typeOf) wanting given} (Var held)) given))
          Just (ByParameter d) -> do
            (cls, at) <- needOf plan n
            dict <- parameter ops plan d cls at
            pure (Just (Expr ann {typedSpan = unwritten, typedType = wanting} (Field dict (methodLabel method))))
          Nothing -> pure Nothing
        pure (maybe (Expr ann (Var name)) (\fn -> outermost ann (foldl apply fn own)) served)
  -- Eq's dictionary holds nothing, and its use was checked all the same.
  [(UseSuper _, n)] -> do
    (cls, _) <- needOf plan n
    if cls == cdName eqClass
      then pure (Expr ann (Record []))
      else outermost ann <$> dictionaryFor ops plan n
  uses -> do
    given <- traverse (dictionaryFor ops plan) (passed plan (map snd (sortOn argumentIndex [u | u@(UseArgument _ _, _) <- uses])))
    own <- case M.lookup name members of
      Just params -> traverse (\(d, cls, v) -> (\t -> Expr (Typed unwritten t []) (Var d)) <$> dictionaryType ops cls (TypeVar v)) params
      Nothing -> pure []
    let dictionaries = own <> given
    pure $ case dictionaries of
      [] -> Expr ann (Var name)
      _ ->
        outermost ann $
          foldl apply (Expr ann {typedSpan = unwritten, typedType = foldr (takes . typeOf) (typedType ann) dictionaries} (Var name)) dictionaries
  where
    argumentIndex (use, _) = case use of
      UseArgument _ i -> i
      _ -> -1

-- | A function given a dictionary, a node nothing wrote.
apply :: Expr Typed -> Expr Typed -> Expr Typed
apply fn dict =
  let result = case typedType (exprAnn fn) of
        TypeFun _ _ to -> to
        other -> other
   in Expr (Typed unwritten result []) (App fn [dict])

takes :: Type -> Type -> Type
takes d acc = TypeFun [d] RowEmpty acc

-- | The last call of a chain the dictionaries add is what was written, so
-- it has the written span and the hover finds it.
outermost :: Typed -> Expr Typed -> Expr Typed
outermost ann (Expr t body) = Expr t {typedSpan = typedSpan ann} body

-- | The uses a dictionary is passed for: all but Eq's, since nothing is
-- passed for Eq.
passed :: Plan -> [Int] -> [Int]
passed plan = filter (\n -> (fst <$> M.lookup n (planNeeds plan)) /= Just (cdName eqClass))

-- | A dictionary a binding takes, or one read from it, a superclass's field
-- at a time.
parameter :: Decls -> Plan -> Identifier -> TyName -> Type -> Infer (Expr Typed)
parameter ops plan d cls at = case M.lookup d (planVia plan) of
  Nothing -> (\t -> Expr (Typed unwritten t []) (Var d)) <$> dictionaryType ops cls at
  Just (from, fromClass, path) -> do
    start <- (\t -> Expr (Typed unwritten t []) (Var from)) <$> dictionaryType ops fromClass at
    foldM
      (\inner sup -> (\t -> Expr (Typed unwritten t []) (Field inner (superLabel sup))) <$> dictionaryType ops sup at)
      start
      path

-- | What a use needs: a class at a type.
needOf :: Plan -> Int -> Infer (TyName, Type)
needOf plan n = maybe (throwType (UnknownType unwritten (TyName "a dictionary"))) pure (M.lookup n (planNeeds plan))

-- | The dictionary that serves a use: a parameter, or an instance's
-- dictionary given what its context needs.
dictionaryFor :: Decls -> Plan -> Int -> Infer (Expr Typed)
dictionaryFor ops plan n = do
  (cls, at) <- needOf plan n
  dict <- dictionaryType ops cls at
  case M.lookup n (planServed plan) of
    Just (ByParameter d) -> parameter ops plan d cls at
    Just (ByInstance held subs) -> do
      given <- traverse (dictionaryFor ops plan) (passed plan subs)
      pure (foldl apply (Expr (Typed unwritten (foldr (takes . typeOf) dict given) []) (Var held)) given)
    Nothing -> throwType (UnknownType unwritten cls)

-- | Where a node is that nothing wrote: one the dictionaries add.
unwritten :: Span
unwritten = Span 0 0

-- | A class's dictionary at a type: a closed record, a field for each
-- method, named by the method, holding the method at that type.
dictionaryType :: Decls -> TyName -> Type -> Infer Type
dictionaryType ops cls at = case M.lookup cls (declClasses ops) of
  -- Eq's is == at the type, which only a superclass's field holds.
  _ | cls == cdName eqClass -> do
    row <- freshRow
    pure (TypeFun [at, at] row TypeBool)
  Nothing -> throwType (UnknownType (Span 0 0) cls)
  Just (param, methods, supers) -> do
    fields <- for methods $ \(method, written) -> do
      others <- traverse (const freshType) (M.fromSet (const ()) (surfaceVars written))
      let assign = M.insert param at others
      ty <- fromMethod assign written
      -- A method with constraints of its own takes their dictionaries
      -- first, the way a binding with constraints does.
      own <- for (ownConstraints written) $ \(cls', v) ->
        dictionaryType ops cls' (M.findWithDefault TypeUnit v assign)
      pure (methodLabel method, foldr takes ty own)
    -- And a superclass's dictionary at the same type, in a field of its own.
    above <- for supers $ \sup -> (,) (superLabel sup) <$> dictionaryType ops sup at
    pure (TypeRecord (sortFields (fields <> above)) Nothing)

-- | The superclasses from one class down to another, each a field to read,
-- when the first has the second through them.
superPath :: Decls -> TyName -> TyName -> Maybe [TyName]
superPath ops from to = go (S.singleton from) [(from, [])]
  where
    go _ [] = Nothing
    go seen ((cls, path) : queue) =
      let supers = maybe [] (\(_, _, s) -> s) (M.lookup cls (declClasses ops))
          next = [(sup, path <> [sup]) | sup <- supers, not (S.member sup seen)]
       in case [p | (sup, p) <- next, sup == to] of
            (found : _) -> Just found
            [] -> go (foldr (S.insert . fst) seen next) (queue <> next)

-- | A method's field in a dictionary: its name as written. An import
-- renames a method by its class's hash, and the dictionary's record was
-- written with the name the instance used, so the label is the name without
-- the hash. One class's methods have different names.
methodLabel :: Identifier -> Label
methodLabel (Identifier m) = Label (baseName m)

-- | Read a bound expression with what its binding said already in place.
--
-- A lambda the signature covers takes its parameter's type from the
-- signature rather than a fresh variable, so the body is read with the
-- parameters known. That is what @==@ needs: it has to know what it compares
-- where it is written, and a signature is where a program says so.
--
-- The signature is followed only as far as the lambdas go. Anything else is
-- read the ordinary way, and 'closeSignature' still says whether the two
-- agree.
-- | Type an expression where the type it must have is known: the
-- parameter of the function it is passed to, what an operation or a case
-- takes, a field of a known record, a signature, or the other branch.
--
-- The type goes down to where it helps. A lambda takes its parameter from
-- it before its body is read, and a record literal becomes the record type
-- with a name that it goes to. Anything else is inferred, and the caller
-- unifies as it would have, so an error still says what it said.
checkAgainst :: Decls -> TypeEnv -> Type -> Expr Span -> Infer (Expr Typed, Row)
checkAgainst ops env expected e@(Expr ann body) = do
  wanted <- zonkType expected
  case body of
    -- A lambda takes what the arrow says it takes, before its body is read.
    -- A type it writes has to agree.
    Lambda params lambdaBody -> do
      shape <- arrowOf wanted
      case shape of
        Just (types, result) | length types == length params -> do
          for_ (zip params types) $ \((_, said), param) -> for_ said $ \ty -> do
            (_, written) <- openSignature ty
            unify ann written param
          (lambdaBody', bodyRow) <-
            checkAgainst ops (bindParams params types env) result lambdaBody
          (,)
            (node ann (TypeFun types bodyRow (typeOf lambdaBody')) types (Lambda params lambdaBody'))
            <$> freshRow
        _ -> infer ops env e
    -- A record written where a record type with a name goes is one of that
    -- type, as though it were written by the name.
    Record fields
      | TypeNamed owner args <- wanted,
        (info : _) <- [info | info <- M.elems (declRecords ops), recordOwner info == owner] ->
          namedRecord ops env ann info args fields
      -- A field of a record whose fields are known is checked against its
      -- type, so a lambda in it knows what it takes.
      | TypeRecord known _ <- wanted -> do
          row <- freshRow
          typed <- traverse (\field -> checkField ops env row (lookup (fst field) known) field) fields
          let ty = TypeRecord (sortFields [(name, typeOf field) | (name, field) <- typed]) Nothing
          pure (node ann ty [] (Record typed), row)
    -- A case of the type it goes to takes that type's arguments.
    Variant name payload
      | Nothing <- M.lookup name (declRecords ops),
        Just info <- M.lookup name (declCases ops),
        TypeNamed owner args <- wanted,
        owner == caseOwner info,
        length args == length (caseParams info) ->
          declaredCase ops env ann name info args payload
    -- Each branch is what goes there.
    If condition this that
      | not (noElse that) -> do
          (condition', conditionRow) <- infer ops env condition
          unify (exprAnn condition) TypeBool (typeOf condition')
          (this', thisRow) <- checkAgainst ops env wanted this
          unify (exprAnn this) wanted (typeOf this')
          (that', thatRow) <- checkAgainst ops env wanted that
          unify (exprAnn that) (typeOf this') (typeOf that')
          row <- freshRow
          traverse_ (unifyRow ann row) [conditionRow, thisRow, thatRow]
          pure (node ann (typeOf this') [] (If condition' this' that'), row)
    Match subject arms -> do
      (subject', row) <- infer ops env subject
      (variant, cases) <- variantOfArms ops (exprAnn subject) arms
      unify (exprAnn subject) variant (typeOf subject')
      typed <- traverse (inferArm ops env cases row wanted) arms
      pure (node ann wanted (map snd typed) (Match subject' (map fst typed)), row)
    -- A binding's body is what goes there.
    Let identifier said bound letBody -> do
      (bound', boundRow, scheme) <- inferBinding ops env (identifier, exprAnn bound) said bound
      (letBody', row) <- checkAgainst ops (M.insert identifier scheme env) wanted letBody
      unifyRow ann boundRow row
      pure (node ann (typeOf letBody') [typeOf bound'] (Let identifier said bound' letBody'), row)
    LetRec group letBody -> do
      (typed, binders, schemes) <- inferGroup ops env group
      let outer = foldr (\(b, scheme) -> M.insert (rbName b) scheme) env (zip group schemes)
      (letBody', row) <- checkAgainst ops outer wanted letBody
      pure (node ann (typeOf letBody') binders (LetRec typed letBody'), row)
    _ -> infer ops env e
  where
    -- A name has to be looked through, or @type fn = int -> int@ would hide
    -- the arrow a signature is pointing at.
    arrowOf ty = do
      ty' <- zonkType ty
      case ty' of
        TypeFun params _ result -> pure (Just (params, result))
        TypeNamed found args ->
          unfold found args >>= maybe (pure Nothing) arrowOf
        _ -> pure Nothing

-- | The type variables the environment has already fixed. Generalising over
-- one of these would be unsound, which is what 'generalise' subtracts.
envTypeFree :: TypeEnv -> Infer (S.Set TypeVarId)
envTypeFree env = do
  subst <- currentSubst
  pure (foldMap (schemeTypeFree . applyScheme subst) (M.elems env))
  where
    schemeTypeFree scheme =
      typeFree (schemeType scheme) `S.difference` S.fromList (schemeTypeVars scheme)

-- | Applying a function absorbs the arrow's row back into the current one.
--
-- The function's type is taken apart by hand when it is already an arrow, so
-- a mismatched argument is reported at the argument and not at the whole
-- application.
--
-- A call gives every argument the function takes, so a function whose arity
-- is known and is not the number given is an error here, which says so.
inferApp :: Decls -> TypeEnv -> Span -> Expr Span -> [Expr Span] -> Infer (Expr Typed, Row)
inferApp ops env ann fn args = do
  (fn', fnRow) <- infer ops env fn
  fnType' <- zonkType (typeOf fn')
  -- What the function takes is what each argument is checked against.
  typedArgs <- case fnType' of
    TypeFun params _ _
      | length params == length args -> zipWithM (checkAgainst ops env) params args
      | otherwise -> throwType (WrongArgumentCount ann (length params) (length args) fnType')
    _ -> traverse (infer ops env) args
  result <- freshType
  row <- freshRow
  case fnType' of
    TypeFun params callRow returned -> do
      for_ (zip3 args typedArgs params) $ \(arg, (arg', _), param) ->
        unify (exprAnn arg) param (typeOf arg')
      unifyRow ann callRow row
      unify ann returned result
    other -> unify (exprAnn fn) other (TypeFun (map (typeOf . fst) typedArgs) row result)
  unifyRow ann fnRow row
  traverse_ (unifyRow ann row . snd) typedArgs
  pure (node ann result [] (App fn' (map fst typedArgs)), row)

-- | The environment with each parameter of a lambda bound to its type. A
-- later parameter of the same name hides an earlier one.
bindParams :: [(Identifier, a)] -> [Type] -> TypeEnv -> TypeEnv
bindParams params types env =
  foldl (\acc ((name, _), ty) -> M.insert name (mono ty) acc) env (zip params types)

-- | The handle rule.
--
-- The body runs in @\<E | eps>@ and everything else runs in @eps@: the return
-- clause, every operation clause, and the continuation each clause binds.
-- That the continuation carries @eps@ and not @\<E | eps>@ is the deep
-- handler rule. A resume reinstalls the handler, so the effect is already
-- served and does not come back.
--
-- Every clause answers the same type, which is what the handle expression
-- answers.
inferHandle ::
  Decls -> TypeEnv -> Span -> Handler (Expr Span) -> Expr Span -> Infer (Expr Typed, Row)
inferHandle ops env ann handler handleBody = do
  residual <- freshRow
  (handleBody', bodyRow) <- infer ops env handleBody
  let bodyType = typeOf handleBody'
  -- One assignment for the effect's parameters, shared by the label this
  -- discharges and by every clause. That is what ties @perform throw x@
  -- inside the body to @throw x k@ in the clause.
  (assign, args) <-
    freshArgs (M.findWithDefault [] (hEffect handler) (declEffects ops))
  unifyRow (exprAnn handleBody) bodyRow (RowExtend (hEffect handler) args residual)
  -- What the handler holds first is worked out outside it, so it runs in
  -- the row the whole handle runs in. Its type is what every clause and the
  -- return clause see, under the name it gives.
  held <- case hState handler of
    Nothing -> pure Nothing
    Just (name, initial) -> do
      (initial', initialRow) <- infer ops env initial
      unifyRow (exprAnn initial) initialRow residual
      pure (Just (name, initial'))
  let heldType = typeOf . snd <$> held
      inner = maybe env (\(name, initial') -> M.insert name (mono (typeOf initial')) env) held
  answer <- freshType
  returned <- case hReturn handler of
    -- No return clause means the implicit @return x -> x@.
    Nothing -> do
      unify (exprAnn handleBody) bodyType answer
      pure Nothing
    Just (identifier, returnBody) -> do
      (returnBody', returnRow) <- infer ops (M.insert identifier (mono bodyType) inner) returnBody
      unify (exprAnn returnBody) answer (typeOf returnBody')
      unifyRow (exprAnn returnBody) returnRow residual
      pure (Just (identifier, returnBody'))
  clauses <- traverse (inferClause ops inner assign residual answer heldType) (hClauses handler)
  let handler' = handler {hState = held, hReturn = returned, hClauses = map fst clauses}
  pure
    ( node
        ann
        answer
        (bodyType : concatMap snd clauses <> maybe [] pure heldType)
        (Handle handleBody' handler'),
      residual
    )

-- | One clause, and the types of the parameter and the continuation it
-- binds, in that order.
--
-- A handler that holds a value resumes with the next one as well, so its
-- continuation takes two arguments. Giving it the first only waits for the
-- second, so that arrow performs nothing.
--
-- The operation's own variables are rigid here. Each perform chooses them,
-- so the clause has to work whatever was chosen, and none of them may leave
-- it. Nothing outside the clause can name one except through what it shares
-- with the clause: the answer, the row, what the handler holds, the effect's
-- parameters and the scope.
inferClause ::
  Decls ->
  TypeEnv ->
  M.Map TyVar Type ->
  Row ->
  Type ->
  Maybe Type ->
  Clause (Expr Span) ->
  Infer (Clause (Expr Typed), [Type])
inferClause ops env assign residual answer heldType clause =
  case M.lookup (cOperation clause) (declOps ops) of
    Nothing -> throwType (UnknownOperation ann (cOperation clause))
    Just info -> do
      (own, param, result) <-
        instantiateOp (\name -> TypeRigid name <$> freshTypeVar) assign info
      -- A handler that holds a value resumes with the next one as well, in
      -- the same call: @k v s@.
      let continuation = case heldType of
            Nothing -> TypeFun [result] residual answer
            Just held -> TypeFun [result, held] residual answer
      let bound =
            M.insert (cParam clause) (mono param)
              . M.insert (cContinuation clause) (mono continuation)
              $ env
      (clauseBody', clauseRow) <- infer ops bound (cBody clause)
      unify ann answer (typeOf clauseBody')
      unifyRow ann clauseRow residual
      unless (null own) $ do
        subst <- currentSubst
        let shared =
              foldMap
                (rigidsOf . applyType subst)
                (answer : maybe [] pure heldType <> M.elems assign)
                <> rigidsOfRow (applyRow subst residual)
                <> foldMap (rigidsOf . schemeType . applyScheme subst) (M.elems env)
        for_ [name | TypeRigid name var <- own, var `S.member` shared] $
          throwType . RigidEscapes ann
      pure (clause {cBody = clauseBody'}, [param, continuation])
  where
    ann = exprAnn (cBody clause)
    rigidsOf ty = case ty of
      TypeRigid _ var -> S.singleton var
      TypeVar _ -> mempty
      TypeInt -> mempty
      TypeBool -> mempty
      TypeString -> mempty
      TypeChar -> mempty
      TypeFloat -> mempty
      TypeInt64 -> mempty
      TypeUnit -> mempty
      TypeRecord fields _ -> foldMap (rigidsOf . snd) fields
      TypeVariant cases _ -> foldMap (rigidsOf . snd) cases
      TypeNamed _ args -> foldMap rigidsOf args
      TypeApply held args -> rigidsOf held <> foldMap rigidsOf args
      TypeArray held -> rigidsOf held
      TypeFun from row to -> foldMap rigidsOf from <> rigidsOfRow row <> rigidsOf to
      TypeRow row -> rigidsOfRow row
    rigidsOfRow row = case row of
      RowExtend _ args rest -> foldMap rigidsOf args <> rigidsOfRow rest
      _ -> mempty

-------------------------------------------------------------------------------
-- rendering
-------------------------------------------------------------------------------

renderTypeError :: Text -> TypeError -> String
renderTypeError source err =
  reportAt Plain source (typeErrorSpan err) (typeErrorMessage err)

typeErrorSpan :: TypeError -> Span
typeErrorSpan = \case
  TypeMismatch s _ _ -> s
  WrongArgumentCount s _ _ _ -> s
  RowMismatch s _ _ -> s
  OccursCheck s _ _ -> s
  RowOccursCheck s _ _ -> s
  MissingLabel s _ _ -> s
  RecursiveRow s _ _ -> s
  UnboundVariable s _ -> s
  NoSuchField s _ _ -> s
  NotARecord s _ _ -> s
  RecordNotWritten s _ -> s
  ShapeIsNotNamed s _ _ -> s
  MissingField s _ _ -> s
  DefaultMismatch s _ _ _ _ -> s
  IfWithoutElse s _ -> s
  NotAVariant s _ -> s
  NotComparable s _ -> s
  SpreadNotKnown s _ -> s
  EqualNotComparable s _ -> s
  UnknownCase s _ -> s
  UnknownType s _ -> s
  UnknownOperation s _ -> s
  PolymorphicBoundaryEffect s _ -> s
  TopLevelPerforms s _ _ -> s
  SignatureTooGeneral s _ _ -> s
  SignatureVariableTied s _ -> s
  RigidEscapes s _ -> s
  MethodNeedsKnownType s _ _ -> s
  NoInstance s _ _ _ -> s
  MethodPerforms s _ _ -> s
  AmbiguousConstraint s _ -> s
  SignatureMissesConstraint s _ _ _ -> s

typeErrorMessage :: TypeError -> String
typeErrorMessage = \case
  TypeMismatch _ left right ->
    let (a, b) = renderBoth left right
     in "cannot match " <> a <> " with " <> b <> rigidNote (rigidIn left <> rigidIn right) <> arityNote left right
  WrongArgumentCount _ wanted given ty ->
    "this function takes "
      <> argumentCount wanted
      <> ", and "
      <> show given
      <> (if given == 1 then " is" else " are")
      <> " given here: "
      <> renderOne ty
      <> ". A function takes all its arguments at once. "
      <> if given < wanted
        then "To give it fewer, write a lambda for the rest, such as \\y -> f x y."
        else "To call the function it answers, put the call in brackets, such as (f x) y."
  IfWithoutElse _ got ->
    "an if with no else gives () when its condition is false, so its then has to give () too, and this gives "
      <> renderOne got
  DefaultMismatch _ (TyName owner) (Label f) wanted got ->
    let (a, b) = renderBoth wanted got
     in "the default of "
          <> T.unpack f
          <> " is "
          <> b
          <> ", and the field holds "
          <> a
          <> case typeRigids wanted of
            [] -> ""
            (TyVar v : _) ->
              ". A "
                <> T.unpack (baseName owner)
                <> " can have any type for "
                <> T.unpack v
                <> ", so its default cannot choose one"
  RowMismatch _ left right ->
    let (a, b) = renderBothRows left right
     in "cannot match the effects " <> a <> " with " <> b
  OccursCheck {} -> "cannot build an infinite type"
  RowOccursCheck _ var row ->
    let (shown, self) = renderBothRows row (RowVar var)
        holders = nub [baseName label | (Effect label, args) <- rowLabels row, occursRow var (RowExtend (Effect label) args RowEmpty)]
     in case holders of
          [] -> "cannot build an infinite effect row: " <> self <> " would have to be {" <> shown <> "}, which holds " <> self <> " again"
          (holder : _) ->
            let name = T.unpack holder
             in "cannot build an infinite effect row: a function that "
                  <> name
                  <> " is given would perform "
                  <> name
                  <> " itself. The effects here are {"
                  <> shown
                  <> "}. Either a function given to "
                  <> name
                  <> " performs "
                  <> name
                  <> ", or a continuation is resumed outside the handler that serves "
                  <> name
  RecursiveRow {} -> "cannot build an infinite effect row"
  MissingLabel _ (Effect label) _ -> "the effect " <> T.unpack (baseName label) <> " is not available here"
  UnboundVariable _ (Identifier identifier) ->
    "the variable " <> T.unpack identifier <> " is not in scope"
  SpreadNotKnown _ (TypeVar _) ->
    "a spread copies every field of its record, and nothing is known here about which record it is."
      <> " A signature says, or a type on a lambda's parameter: \\s: State -> .."
  SpreadNotKnown _ other ->
    "a spread copies every field of its record, and "
      <> renderOne other
      <> " could have more. A signature says which record it is, or a type on a"
      <> " lambda's parameter: \\s: State -> .."
  NoSuchField _ (Label name) recordType ->
    "there is no field " <> T.unpack name <> " in " <> renderOne recordType
  NotARecord _ (Label name) other ->
    "cannot read the field " <> T.unpack name <> " of " <> renderOne other
  NotAVariant _ other -> "cannot match on " <> renderOne other <> ", it is not a variant"
  ShapeIsNotNamed _ named@(TypeNamed (TyName t) _) shape@(TypeRecord {}) ->
    let name = T.unpack (baseName t)
     in renderOne shape <> " is not a " <> renderOne named <> ". A " <> name <> " is built by its name: " <> name <> " { .. }"
  ShapeIsNotNamed _ named shape ->
    renderOne shape <> " is not a " <> renderOne named <> ". A declared variant is built by its cases"
  MissingField _ named (Label field) ->
    "a " <> renderOne named <> " has a field " <> T.unpack field <> ", and it is not written here"
  RecordNotWritten _ (TyName t) ->
    let name = T.unpack (baseName t)
     in "a " <> name <> " is built with its fields written: " <> name <> " { .. }"
  EqualNotComparable _ (TypeVar _) ->
    "equal has to know what it compares, and nothing here says."
      <> " A binding around it would take Eq of it, and main takes nothing: it is what the program runs"
  EqualNotComparable _ other ->
    "equal cannot compare "
      <> renderOne other
      <> ". It compares the way == does, and == cannot either"
  NotComparable _ (TypeVar _) ->
    "== has to know what it compares, and nothing here says."
      <> " A binding around it would take Eq of it, and main takes nothing: it is what the program runs"
  NotComparable _ (TypeRigid (TyVar name) _) ->
    "== cannot compare " <> T.unpack name <> ", because the operation says it is any type"
  NotComparable _ other ->
    "== cannot compare "
      <> renderOne other
      <> ". It walks a record, a variant and an array, but a function has no answer"
      <> " and an open one does not say what it holds"
  UnknownCase _ (Label name) -> "no variant declares the case " <> T.unpack name
  UnknownType _ (TyName name) -> "no type named " <> T.unpack name <> " is declared"
  UnknownOperation _ (Operation operation) ->
    "no effect declares the operation " <> T.unpack operation
  PolymorphicBoundaryEffect _ (Effect label) ->
    "the effect " <> T.unpack label <> " is polymorphic, so it cannot be an import"
  TopLevelPerforms _ (Identifier held) (Effect label) ->
    let name = T.unpack (baseName held)
     in name
          <> " performs "
          <> T.unpack (baseName label)
          <> " where it is bound, and only main may: main is what the program runs. Give "
          <> name
          <> " a parameter, so it runs when it is called, or move it into main"
  SignatureTooGeneral _ (TyVar wrote) got ->
    "the signature says "
      <> T.unpack wrote
      <> ", which is any type, but the body needs "
      <> renderOne got
      <> " there"
      -- A one-letter name is meant as a variable. A longer one may be a
      -- type written in lower case, which is always a variable.
      <> ( if T.length wrote > 1
             then ". A type's name starts with a capital letter, so " <> T.unpack wrote <> " is a variable here"
             else ""
         )
  SignatureVariableTied _ (TyVar wrote) ->
    "the signature says "
      <> T.unpack wrote
      <> " is any type, but the body ties it to one the signature already has"
  RigidEscapes _ (TyVar name) ->
    "the operation says "
      <> T.unpack name
      <> " is any type, so it cannot leave the clause that handles it"
  MethodNeedsKnownType _ (Identifier m) _ ->
    T.unpack (baseName m)
      <> " has to know which type it is used at here, to choose an instance,"
      <> " and nothing here says which: not the type of the binding it is in, and not a type it meets"
  NoInstance _ (TyName c) (Identifier "$super") ty ->
    "this instance needs one of "
      <> T.unpack (baseName c)
      <> " for "
      <> renderOne ty
      <> ", the class above its own, and there is none above here"
  NoInstance _ (TyName c) (Identifier m) ty ->
    "there is no instance of "
      <> T.unpack (baseName c)
      <> " for "
      <> renderOne ty
      <> " above here, so "
      <> T.unpack (baseName m)
      <> " cannot be used at it"
  SignatureMissesConstraint _ (Identifier name) (TyName c) (TyVar v)
    | T.elem '@' name ->
        "this instance's "
          <> T.unpack (baseName (T.takeWhile (/= '@') name))
          <> " needs "
          <> T.unpack (baseName c)
          <> " "
          <> T.unpack v
          <> ", so the instance has to say so: where "
          <> T.unpack (baseName c)
          <> " "
          <> T.unpack v
  SignatureMissesConstraint _ (Identifier name) (TyName c) (TyVar v) ->
    T.unpack (baseName name)
      <> " needs "
      <> T.unpack (baseName c)
      <> " "
      <> T.unpack v
      <> ", so its signature has to say so: where "
      <> T.unpack (baseName c)
      <> " "
      <> T.unpack v
  AmbiguousConstraint _ (TyName c) ->
    "a binding of this group needs an instance of "
      <> T.unpack (baseName c)
      <> " at a type its own type does not mention, so no use of it could say which"
  MethodPerforms _ (Identifier held) row ->
    T.unpack (baseName (T.takeWhile (/= '@') held))
      <> " performs "
      <> intercalate ", " [T.unpack (baseName e) | (Effect e, _) <- rowLabels row]
      <> ", and a method may not perform"
  where
    typeRigids = \case
      TypeRigid v _ -> [v]
      TypeFun from _ to -> foldMap typeRigids from <> typeRigids to
      TypeNamed _ args -> concatMap typeRigids args
      TypeApply held args -> typeRigids held <> concatMap typeRigids args
      TypeArray held -> typeRigids held
      TypeRecord fields _ -> concatMap (typeRigids . snd) fields
      TypeVariant cases _ -> concatMap (typeRigids . snd) cases
      _ -> []
    rigidIn = \case
      TypeRigid (TyVar name) _ -> [name]
      _ -> []
    rigidNote = \case
      [] -> ""
      (name : _) ->
        ". The operation says "
          <> T.unpack name
          <> " is any type, so the clause cannot choose one"

-- | "one argument", "2 arguments".
argumentCount :: Int -> String
argumentCount 1 = "one argument"
argumentCount n = show n <> " arguments"

-- | What to say when two function types differ in how many arguments they
-- take, which is easy to miss in two long types.
arityNote :: Type -> Type -> String
arityNote (TypeFun a _ _) (TypeFun b _ _)
  | length a /= length b =
      ". One is a function of "
        <> argumentCount (length a)
        <> " and the other of "
        <> argumentCount (length b)
        <> ", and a function takes all its arguments at once"
arityNote _ _ = ""

-- | One type on its own.
renderOne :: Type -> String
renderOne ty = fst (renderBoth ty ty)

-- | Names for the variables of two types, shared, so the same variable reads
-- the same in both halves of a message.
data Names = Names (M.Map TypeVarId String) (M.Map RowVarId String)

renderBoth :: Type -> Type -> (String, String)
renderBoth left right = (renderType names left, renderType names right)
  where
    names =
      nameVars
        (typeVarsInOrder left <> typeVarsInOrder right)
        (rowVarsOfTypeInOrder left <> rowVarsOfTypeInOrder right)

renderBothRows :: Row -> Row -> (String, String)
renderBothRows left right = (renderRow names left, renderRow names right)
  where
    names = nameVars [] (rowVarsInOrder left <> rowVarsInOrder right)

nameVars :: [TypeVarId] -> [RowVarId] -> Names
nameVars typeVars rowVars =
  Names
    (M.fromList (zip (nub typeVars) (alphabet "abcdefghijklmnopqrstuvwxyz")))
    (M.fromList (zip (nub rowVars) (alphabet "e")))
  where
    alphabet letters =
      [[letter] | letter <- letters]
        <> [letter : show n | n <- [(1 :: Int) ..], letter <- letters]

renderType :: Names -> Type -> String
renderType names@(Names typeNames _) = \case
  TypeVar var -> M.findWithDefault "?" var typeNames
  TypeRigid (TyVar name) _ -> T.unpack name
  TypeInt -> "Int"
  TypeBool -> "Bool"
  TypeString -> "String"
  TypeChar -> "Char"
  TypeFloat -> "Float"
  TypeInt64 -> "Int64"
  TypeRecord fields tailVar ->
    "{"
      <> intercalate ", " [T.unpack name <> ": " <> renderType names ty | (Label name, ty) <- fields]
      <> maybe "" (\var -> " | " <> M.findWithDefault "?" var typeNames) tailVar
      <> "}"
  TypeVariant cases tailVar ->
    "<"
      <> intercalate ", " [T.unpack (baseName name) <> ": " <> renderType names ty | (Label name, ty) <- cases]
      <> maybe "" (\var -> " | " <> M.findWithDefault "?" var typeNames) tailVar
      <> ">"
  -- A message names a type the way its file did, without what linking
  -- added.
  -- The hidden rows are not written, so a message leaves them off.
  TypeNamed (TyName name) args -> case fst (splitRows args) of
    [] -> T.unpack (baseName name)
    written -> T.unpack (baseName name) <> "<" <> intercalate ", " (map (renderType names) written) <> ">"
  TypeRow row -> "{" <> renderRow names row <> "}"
  TypeApply held args ->
    renderType names held <> "<" <> intercalate ", " (map (renderType names) args) <> ">"
  TypeArray held -> "Array<" <> renderType names held <> ">"
  TypeUnit -> "Unit"
  -- Every parameter, then the answer. A function in either place is in
  -- brackets, since an arrow chain is one function of every parameter.
  TypeFun from row to ->
    concatMap (\param -> renderAtom names param <> " -> ") (init from)
      <> renderAtom names (last from)
      <> arrow names row
      <> renderAtom names to

-- | A function inside an arrow chain needs brackets.
renderAtom :: Names -> Type -> String
renderAtom names ty = case ty of
  TypeFun {} -> "(" <> renderType names ty <> ")"
  _ -> renderType names ty

-- | A closed empty row says nothing, so it is left off.
arrow :: Names -> Row -> String
arrow names row = case row of
  RowEmpty -> " -> "
  _ -> " -{" <> renderRow names row <> "}-> "

renderRow :: Names -> Row -> String
renderRow names@(Names _ rowNames) row = case row of
  RowEmpty -> ""
  RowVar var -> M.findWithDefault "?" var rowNames
  RowExtend (Effect label) args rest ->
    let applied
          | null (fst (splitRows args)) = T.unpack (baseName label)
          | otherwise =
              T.unpack (baseName label)
                <> "<"
                <> intercalate ", " (map (renderType names) (fst (splitRows args)))
                <> ">"
     in case renderRow names rest of
          "" -> applied
          shown -> applied <> ", " <> shown

typeVarsInOrder :: Type -> [TypeVarId]
typeVarsInOrder = \case
  TypeVar var -> [var]
  TypeRigid {} -> []
  TypeInt -> []
  TypeBool -> []
  TypeString -> []
  TypeChar -> []
  TypeFloat -> []
  TypeInt64 -> []
  TypeRecord fields tailVar ->
    concatMap (typeVarsInOrder . snd) fields <> maybe [] pure tailVar
  TypeVariant cases tailVar ->
    concatMap (typeVarsInOrder . snd) cases <> maybe [] pure tailVar
  TypeNamed _ args -> concatMap typeVarsInOrder args
  TypeApply held args -> typeVarsInOrder held <> concatMap typeVarsInOrder args
  TypeArray held -> typeVarsInOrder held
  TypeUnit -> []
  TypeFun from row to ->
    concatMap typeVarsInOrder from <> typeVarsOfRowInOrder row <> typeVarsInOrder to
  TypeRow row -> typeVarsOfRowInOrder row

typeVarsOfRowInOrder :: Row -> [TypeVarId]
typeVarsOfRowInOrder = \case
  RowEmpty -> []
  RowVar _ -> []
  RowExtend _ args rest ->
    concatMap typeVarsInOrder args <> typeVarsOfRowInOrder rest

rowVarsOfTypeInOrder :: Type -> [RowVarId]
rowVarsOfTypeInOrder = \case
  TypeVar _ -> []
  TypeRigid {} -> []
  TypeInt -> []
  TypeBool -> []
  TypeString -> []
  TypeChar -> []
  TypeFloat -> []
  TypeInt64 -> []
  TypeRecord fields _ -> concatMap (rowVarsOfTypeInOrder . snd) fields
  TypeVariant cases _ -> concatMap (rowVarsOfTypeInOrder . snd) cases
  TypeNamed _ args -> concatMap rowVarsOfTypeInOrder args
  TypeApply held args -> rowVarsOfTypeInOrder held <> concatMap rowVarsOfTypeInOrder args
  TypeArray held -> rowVarsOfTypeInOrder held
  TypeUnit -> []
  TypeFun from row to ->
    concatMap rowVarsOfTypeInOrder from <> rowVarsInOrder row <> rowVarsOfTypeInOrder to
  TypeRow row -> rowVarsInOrder row

rowVarsInOrder :: Row -> [RowVarId]
rowVarsInOrder = \case
  RowEmpty -> []
  RowVar var -> [var]
  -- A label's arguments can hold rows: a function's, or a name's hidden
  -- ones. A scheme quantifies those too, or every use would share them.
  RowExtend _ args rest -> concatMap rowVarsOfTypeInOrder args <> rowVarsInOrder rest
