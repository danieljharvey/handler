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
    toSurface,
    renderTypeError,
  )
where

import Compiler.Report (Colour (Plain), reportAt)
import Compiler.Typecheck.Types
import Compiler.Typecheck.Unify (rewriteRow, rowTail, unify, unifyRow)
import Compiler.Types
import Control.Monad (foldM_, unless)
import Data.Foldable (for_, traverse_)
import Data.List (intercalate, nub, nubBy)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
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
-- | A case name, and what it takes to build the variant it belongs to: the
-- declaration's type parameters, this case's payload, and every case.
--
-- The parameters are here because one assignment has to serve the payload
-- and every case together. Reading them separately would give the @a@ of
-- @Some : a@ a different variable from the @a@ of another case.
type CaseEnv = M.Map Label ([TyVar], Ty, [(Label, Ty)])

-- | Everything the declarations say. Passed around as one thing, because
-- every rule that needs one of these may need the other.
data Decls = Decls
  { declOps :: OpEnv,
    declCases :: CaseEnv,
    -- | The parameters of each effect, so a handler can make one assignment
    -- for the whole group without naming an operation first.
    declEffects :: M.Map Effect [TyVar]
  }

caseEnv :: [TypeDecl] -> CaseEnv
caseEnv types =
  M.fromList
    [ (name, (params, payload, cases))
    | TypeDecl _ _ params (TVariant cases) <- types,
      (name, payload) <- cases
    ]

operationEnv :: [EffectDecl] -> OpEnv
operationEnv decls =
  M.fromList
    [ (opName sig, OpInfo (edName decl) (edParams decl) (opParam sig) (opResult sig))
    | decl <- decls,
      sig <- edOps decl
    ]

effectEnv :: [EffectDecl] -> M.Map Effect [TyVar]
effectEnv decls = M.fromList [(edName decl, edParams decl) | decl <- decls]

-- | The effects whose signatures mention a type variable that is not one of
-- the effect's own parameters.
--
-- Such an effect cannot be an import, because the host cannot make a value of
-- unknown type. It must be handled inside the program.
--
-- A parameter does not count. @error<e>@ is answered by the row, so its
-- argument is a real type by the time the world is written, and
-- 'boundaryCheck' is what says the argument is settled.
polymorphicEffects :: [EffectDecl] -> S.Set Effect
polymorphicEffects decls =
  S.fromList
    [ edName decl
    | decl <- decls,
      sig <- edOps decl,
      let free = surfaceVars (opParam sig) <> surfaceVars (opResult sig),
      not (S.null (free `S.difference` S.fromList (edParams decl)))
    ]

surfaceVars :: Ty -> S.Set TyVar
surfaceVars = \case
  TInt -> mempty
  TBool -> mempty
  TString -> mempty
  TRecord fields -> foldMap (surfaceVars . snd) fields
  TVariant cases -> foldMap (surfaceVars . snd) cases
  TNamed _ args -> foldMap surfaceVars args
  TUnit -> mempty
  TVar var -> S.singleton var
  TFun from to -> surfaceVars from <> surfaceVars to

-------------------------------------------------------------------------------
-- schemes
-------------------------------------------------------------------------------

mono :: Type -> Scheme
mono = Scheme [] []

-- | Give the scheme's quantified variables fresh solvable ones.
instantiate :: Scheme -> Infer Type
instantiate (Scheme typeVars rowVars ty) = do
  types <- traverse (\var -> (,) var <$> freshType) typeVars
  rows <- traverse (\var -> (,) var <$> freshRow) rowVars
  pure (applyType (Subst (M.fromList types) (M.fromList rows)) ty)

-- | Quantify over what the environment does not already hold.
generalise :: TypeEnv -> Type -> Infer Scheme
generalise env ty = do
  ty' <- zonkType ty
  subst <- currentSubst
  let bound = map (applyScheme subst) (M.elems env)
      boundTypeVars = foldMap schemeTypeFree bound
      boundRowVars = foldMap schemeRowFree bound
  pure
    Scheme
      { schemeTypeVars = S.toList (typeFree ty' `S.difference` boundTypeVars),
        schemeRowVars = S.toList (rowFreeOfType ty' `S.difference` boundRowVars),
        schemeType = ty'
      }
  where
    schemeTypeFree scheme =
      typeFree (schemeType scheme) `S.difference` S.fromList (schemeTypeVars scheme)
    schemeRowFree scheme =
      rowFreeOfType (schemeType scheme) `S.difference` S.fromList (schemeRowVars scheme)

typeFree :: Type -> S.Set TypeVarId
typeFree = \case
  TypeVar var -> S.singleton var
  TypeRigid {} -> mempty
  TypeInt -> mempty
  TypeBool -> mempty
  TypeString -> mempty
  TypeRecord fields tailVar ->
    foldMap (typeFree . snd) fields <> maybe mempty S.singleton tailVar
  -- The tail is a variable, so it is free until something solves it.
  TypeVariant cases tailVar ->
    foldMap (typeFree . snd) cases <> maybe mempty S.singleton tailVar
  TypeNamed _ args -> foldMap typeFree args
  TypeUnit -> mempty
  -- A row carries the arguments of every label it has, so a type variable
  -- can be free inside one.
  TypeFun from row to -> typeFree from <> typeFreeOfRow row <> typeFree to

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
  TypeRecord fields _ -> foldMap (rowFreeOfType . snd) fields
  TypeVariant cases _ -> foldMap (rowFreeOfType . snd) cases
  TypeNamed _ args -> foldMap rowFreeOfType args
  TypeUnit -> mempty
  TypeFun from row to ->
    rowFreeOfType from <> rowFreeOfRow row <> rowFreeOfType to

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
  (,,) (map snd pairs)
    <$> fromSurface assign (oiParam info)
    <*> fromSurface assign (oiResult info)

-- | The other direction, for the types a boundary can name.
--
-- 'Nothing' for a variable or an arrow, because neither has a surface type
-- that means anything at a boundary.
toSurface :: Type -> Maybe Ty
toSurface = \case
  TypeInt -> Just TInt
  TypeBool -> Just TBool
  TypeString -> Just TString
  TypeUnit -> Just TUnit
  -- An open record has no surface form, the same as an open variant.
  TypeRecord fields Nothing ->
    TRecord <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) fields
  -- An open variant has no surface form, because no syntax writes one. So it
  -- cannot be the answer of a program and it cannot cross a boundary.
  TypeVariant cases Nothing ->
    TVariant <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) cases
  TypeNamed name args -> TNamed name <$> traverse toSurface args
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
-- The final substitution is applied to the whole tree at the end, because a
-- node's type can be settled by something much later in the program.
typecheckTyped ::
  Program Span -> Either TypeError (Program Typed, Type, [(Effect, [Ty])])
typecheckTyped program = runInfer (typeTable (pTypes program)) $ do
  let ops =
        Decls
          { declOps = operationEnv (pDecls program),
            declCases = caseEnv (pTypes program),
            declEffects = effectEnv (pDecls program)
          }
      polymorphic = polymorphicEffects (pDecls program)
      ann = exprAnn (pBody program)
  (body, row) <- infer ops mempty (pBody program)
  closeRow row
  labels <- nubBy sameLabel . rowLabels <$> zonkRow row
  imports <- traverse (boundaryCheck ann polymorphic) labels
  subst <- currentSubst
  pure
    ( program {pBody = fmap (zonkTyped subst) body},
      applyType subst (typeOf body),
      imports
    )
  where
    sameLabel (a, _) (b, _) = a == b
    -- An import needs a settled type for every argument, as well as a
    -- signature with no variable of its own. A variable left in either one
    -- is a value the host cannot make.
    boundaryCheck ann polymorphic (label, args)
      | S.member label polymorphic = throwType (PolymorphicBoundaryEffect ann label)
      | otherwise = case traverse toSurface args of
          Just surfaces -> pure (label, surfaces)
          Nothing -> throwType (PolymorphicBoundaryEffect ann label)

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
infer :: Decls -> TypeEnv -> Expr Span -> Infer (Expr Typed, Row)
infer ops env (Expr ann body) = case body of
  Lit lit@(LInt _) -> (,) (node ann TypeInt [] (Lit lit)) <$> freshRow
  Lit lit@(LBool _) -> (,) (node ann TypeBool [] (Lit lit)) <$> freshRow
  Lit lit@(LString _) -> (,) (node ann TypeString [] (Lit lit)) <$> freshRow
  Lit LUnit -> (,) (node ann TypeUnit [] (Lit LUnit)) <$> freshRow
  Var identifier -> case M.lookup identifier env of
    Nothing -> throwType (UnboundVariable ann identifier)
    Just scheme -> do
      ty <- instantiate scheme
      (,) (node ann ty [] (Var identifier)) <$> freshRow
  -- The body's row moves onto the arrow. Making the closure performs nothing,
  -- so the lambda itself gets a fresh open row.
  Lambda identifier lambdaBody -> do
    param <- freshType
    (lambdaBody', row) <- infer ops (M.insert identifier (mono param) env) lambdaBody
    (,)
      (node ann (TypeFun param row (typeOf lambdaBody')) [param] (Lambda identifier lambdaBody'))
      <$> freshRow
  App fn arg -> inferApp ops env ann fn arg
  -- The fields run left to right, as written, but the type sorts them, so
  -- @{x = 1, y = 2}@ and @{y = 2, x = 1}@ are the same record.
  Record fields -> do
    row <- freshRow
    typed <- traverse (inferField ops env row) fields
    let ty = TypeRecord (sortFields [(name, typeOf field) | (name, field) <- typed]) Nothing
    pure (node ann ty [] (Record typed), row)
  -- A closed record, so the record's type has to be known here. There is no
  -- row variable yet, which is why @\r -> r.x@ does not typecheck.
  -- Which variant a case belongs to is looked up, not inferred, because a
  -- closed variant cannot be worked out from one case.
  -- A declared case names its variant, so this builds the whole closed
  -- variant. A case nothing declares is the only one known, and the rest is
  -- an open tail: two such sites then join into one variant, and a @match@
  -- closes what they came to.
  Variant name payload -> case M.lookup name (declCases ops) of
    Nothing -> do
      (payload', row) <- infer ops env payload
      tailVar <- freshTypeVar
      let ty = TypeVariant [(name, typeOf payload')] (Just tailVar)
      pure (node ann ty [] (Variant name payload'), row)
    Just (params, carries, cases) -> do
      (payload', row) <- infer ops env payload
      -- One fresh variable for each parameter, shared by this case's payload
      -- and by every other case. That is what makes @Some 1@ say the @None@
      -- of the same @option<int>@ carries a unit and not something else.
      assign <- freshFor params
      expected <- fromSurface assign carries
      unify (exprAnn payload) expected (typeOf payload')
      whole <- traverse (\(c, ty) -> (,) c <$> fromSurface assign ty) cases
      let ty = TypeVariant (sortFields whole) Nothing
      pure (node ann ty [] (Variant name payload'), row)
  -- Every arm answers the same type and runs in the same row. The resolve
  -- pass already checked that the arms are exactly the variant's cases.
  -- The arms say which variant this is, the same way a constructor does. So
  -- @\r -> match r with { Ok n -> ..; Err e -> .. }@ works, even though a
  -- closed variant cannot be worked out from the subject alone.
  Match subject arms -> do
    (subject', row) <- infer ops env subject
    expected <- variantOfArms ops (exprAnn subject) arms
    unify (exprAnn subject) expected (typeOf subject')
    case expected of
      TypeVariant cases _ -> do
        answer <- freshType
        typed <- traverse (inferArm ops env cases row answer) arms
        pure (node ann answer (map snd typed) (Match subject' (map fst typed)), row)
      other -> throwType (NotAVariant (exprAnn subject) other)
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
      -- Nothing is known yet, so this is what makes it a record at all.
      TypeVar {} -> grow
      other -> throwType (NotARecord ann name other)
  -- The operator decides what each operand takes and what comes back.
  Prim op operands -> do
    inferred <- traverse (infer ops env) operands
    case primOperandTypes op of
      -- The operator names the type of each operand, in order.
      Just surfaces ->
        sequence_
          [ do
              wanted <- fromSurface mempty surface
              unify (exprAnn operand) wanted (typeOf operand')
          | (surface, operand, (operand', _)) <- zip3 surfaces operands inferred
          ]
      -- @==@ takes the type it is given, so the operands match each other.
      -- Which type that is has to be known here, the way a field read has to
      -- know its record.
      Nothing -> case (operands, inferred) of
        ([_, right], [(left', _), (right', _)]) -> do
          unify (exprAnn right) (typeOf left') (typeOf right')
          ok <- comparable ann (typeOf left')
          unless ok $ do
            shape <- shapeOf ann (typeOf left')
            throwType (NotComparable ann shape)
        _ -> pure ()
    row <- freshRow
    traverse_ (\(_, operandRow) -> unifyRow ann operandRow row) inferred
    result <- fromSurface mempty (primResultType op)
    pure (node ann result [] (Prim op (map fst inferred)), row)
  -- One branch runs, but either may, so both share a type and a row.
  If condition this that -> do
    (condition', conditionRow) <- infer ops env condition
    unify (exprAnn condition) TypeBool (typeOf condition')
    (this', thisRow) <- infer ops env this
    (that', thatRow) <- infer ops env that
    unify (exprAnn that) (typeOf this') (typeOf that')
    row <- freshRow
    unifyRow ann conditionRow row
    unifyRow ann thisRow row
    unifyRow ann thatRow row
    pure (node ann (typeOf this') [] (If condition' this' that'), row)
  -- A signature goes in before the body is read, so what it says about the
  -- parameters is known inside it.
  Let identifier said bound letBody -> do
    (bound', boundRow) <- case said of
      Nothing -> infer ops env bound
      Just written -> do
        (assign, declared) <- openSignature written
        (bound', boundRow) <- inferAgainst ops env declared bound
        closeSignature env (exprAnn bound) assign declared (typeOf bound')
        pure (bound', boundRow)
    -- Generalise values only. That is the syntactic value restriction.
    scheme <-
      if isValue bound
        then generalise env (typeOf bound')
        else pure (mono (typeOf bound'))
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
    -- One arrow for each binding, and every name in scope in every body.
    -- That is what makes the group mutual rather than a run of separate
    -- bindings.
    arrows <- traverse (const recArrow) group
    let known =
          foldr
            (\(b, (_, _, _, self)) -> M.insert (rbName b) (mono self))
            env
            (zip group arrows)
    typed <- for (zip group arrows) $ \(b, (paramType, lambdaRow, resultType, self)) -> do
      let at = exprAnn (rbBody b)
      -- A signature goes in before the body is read, so the parameter and the
      -- result are known inside it. The arrow is ours, so unifying is all it
      -- takes; a plain @let@ has to peel the lambdas by hand instead.
      said <- traverse openSignature (rbSignature b)
      for_ said $ \(_, declared) -> unify at declared self
      let inner = M.insert (rbParam b) (mono paramType) known
      (body', bodyRow) <- case said of
        Nothing -> infer ops inner (rbBody b)
        Just _ -> inferAgainst ops inner resultType (rbBody b)
      unify at resultType (typeOf body')
      unifyRow at lambdaRow bodyRow
      for_ said $ \(assign, declared) -> closeSignature env at assign declared self
      pure b {rbBody = body'}
    -- Recursion is monomorphic inside the group and general outside it, so
    -- every binding is generalised only once every body has been read.
    schemes <- traverse (\(_, _, _, self) -> generalise env self) arrows
    let outer =
          foldr
            (\(b, scheme) -> M.insert (rbName b) scheme)
            env
            (zip group schemes)
    (letBody', row) <- infer ops outer letBody
    pure
      ( node
          ann
          (typeOf letBody')
          (concat [[self, paramType] | (paramType, _, _, self) <- arrows])
          (LetRec typed letBody'),
        row
      )
    where
      recArrow = do
        paramType <- freshType
        resultType <- freshType
        lambdaRow <- freshRow
        pure (paramType, lambdaRow, resultType, TypeFun paramType lambdaRow resultType)
  Perform effect operation arg -> case M.lookup operation (declOps ops) of
    Nothing -> throwType (UnknownOperation ann operation)
    Just info -> do
      -- One fresh variable for each parameter of the effect. They go into the
      -- row beside the label, so two performs of one effect in one row have
      -- to agree on them and the handler sees what they settled on.
      (assign, args) <- freshArgs (oiParams info)
      (_, param, result) <- instantiateOp (const freshType) assign info
      (arg', argRow) <- infer ops env arg
      unify (exprAnn arg) param (typeOf arg')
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
comparable :: Span -> Type -> Infer Bool
comparable ann = go mempty
  where
    go seen ty = do
      ty' <- zonkType ty
      case ty' of
        TypeInt -> pure True
        TypeBool -> pure True
        TypeString -> pure True
        TypeUnit -> pure True
        TypeRecord fields Nothing -> and <$> traverse (go seen . snd) fields
        TypeVariant cases Nothing -> and <$> traverse (go seen . snd) cases
        TypeNamed name args
          | name `S.member` seen -> pure True
          | otherwise -> do
              found <- unfold name args
              maybe (throwType (UnknownType ann name)) (go (S.insert name seen)) found
        _ -> pure False

-- | The whole variant an arm's case belongs to.
variantOfArms :: Decls -> Span -> [Arm (Expr Span)] -> Infer Type
variantOfArms ops ann arms = case arms of
  [] -> throwType (NotAVariant ann TypeUnit)
  (first : _) -> case M.lookup (armCase first) (declCases ops) of
    -- No declaration says what the whole variant is, so the arms do. It is
    -- closed, because a match has to cover every case it can be given.
    Nothing -> do
      built <- traverse (\arm -> (,) (armCase arm) <$> freshType) arms
      pure (TypeVariant (sortFields built) Nothing)
    Just (params, _, cases) -> do
      assign <- freshFor params
      whole <- traverse (\(c, ty) -> (,) c <$> fromSurface assign ty) cases
      pure (TypeVariant (sortFields whole) Nothing)

-- | One fresh type variable for each parameter of a declaration.
freshFor :: [TyVar] -> Infer (M.Map TyVar Type)
freshFor params = fst <$> freshArgs params

-- | The same, and the variables in order beside it. A row wants the order,
-- and 'fromSurface' wants the map.
freshArgs :: [TyVar] -> Infer (M.Map TyVar Type, [Type])
freshArgs params = do
  pairs <- traverse (\param -> (,) param <$> freshType) params
  pure (M.fromList pairs, map snd pairs)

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
    (armBody', armRow) <- infer ops bound (armBody arm)
    unify (exprAnn (armBody arm)) answer (typeOf armBody')
    unifyRow (exprAnn (armBody arm)) armRow row
    pure (arm {armBody = armBody'}, carries)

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

-- | Unify what the binding said with what its body gives, then check the
-- variables it wrote.
closeSignature :: TypeEnv -> Span -> M.Map TyVar Type -> Type -> Type -> Infer ()
closeSignature env ann assign declared inferred = do
  unify ann declared inferred
  solved <- traverse zonkType assign
  held <- envTypeFree env
  foldM_ (check held) mempty (M.toList solved)
  where
    check held seen (wrote, got) = case got of
      TypeVar var
        | var `S.member` seen || var `S.member` held ->
            throwType (SignatureVariableTied ann wrote)
        | otherwise -> pure (S.insert var seen)
      other -> throwType (SignatureTooGeneral ann wrote other)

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
inferAgainst :: Decls -> TypeEnv -> Type -> Expr Span -> Infer (Expr Typed, Row)
inferAgainst ops env declared e = do
  shape <- arrowOf declared
  case (exprBody e, shape) of
    (Lambda identifier lambdaBody, Just (param, result)) -> do
      (lambdaBody', bodyRow) <-
        inferAgainst ops (M.insert identifier (mono param) env) result lambdaBody
      (,)
        ( node
            (exprAnn e)
            (TypeFun param bodyRow (typeOf lambdaBody'))
            [param]
            (Lambda identifier lambdaBody')
        )
        <$> freshRow
    _ -> infer ops env e
  where
    -- A name has to be looked through, or @type fn = int -> int@ would hide
    -- the arrow a signature is pointing at.
    arrowOf ty = do
      ty' <- zonkType ty
      case ty' of
        TypeFun param _ result -> pure (Just (param, result))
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

-- | Only these may be generalised.
isValue :: Expr a -> Bool
isValue (Expr _ body) = case body of
  Var _ -> True
  Lit _ -> True
  Lambda _ _ -> True
  _ -> False

-- | Applying a function absorbs the arrow's row back into the current one.
--
-- The function's type is taken apart by hand when it is already an arrow, so
-- a mismatched argument is reported at the argument and not at the whole
-- application.
inferApp :: Decls -> TypeEnv -> Span -> Expr Span -> Expr Span -> Infer (Expr Typed, Row)
inferApp ops env ann fn arg = do
  (fn', fnRow) <- infer ops env fn
  (arg', argRow) <- infer ops env arg
  result <- freshType
  row <- freshRow
  fnType' <- zonkType (typeOf fn')
  case fnType' of
    TypeFun param callRow returned -> do
      unify (exprAnn arg) param (typeOf arg')
      unifyRow ann callRow row
      unify ann returned result
    other -> unify (exprAnn fn) other (TypeFun (typeOf arg') row result)
  unifyRow ann fnRow row
  unifyRow ann argRow row
  pure (node ann result [] (App fn' arg'), row)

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
      continuation <- case heldType of
        Nothing -> pure (TypeFun result residual answer)
        Just held -> do
          waits <- freshRow
          pure (TypeFun result waits (TypeFun held residual answer))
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
      TypeUnit -> mempty
      TypeRecord fields _ -> foldMap (rigidsOf . snd) fields
      TypeVariant cases _ -> foldMap (rigidsOf . snd) cases
      TypeNamed _ args -> foldMap rigidsOf args
      TypeFun from row to -> rigidsOf from <> rigidsOfRow row <> rigidsOf to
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
  RowMismatch s _ _ -> s
  OccursCheck s _ _ -> s
  RowOccursCheck s _ _ -> s
  MissingLabel s _ _ -> s
  RecursiveRow s _ _ -> s
  UnboundVariable s _ -> s
  NoSuchField s _ _ -> s
  NotARecord s _ _ -> s
  NotAVariant s _ -> s
  NotComparable s _ -> s
  UnknownCase s _ -> s
  UnknownType s _ -> s
  UnknownOperation s _ -> s
  PolymorphicBoundaryEffect s _ -> s
  SignatureTooGeneral s _ _ -> s
  SignatureVariableTied s _ -> s
  RigidEscapes s _ -> s

typeErrorMessage :: TypeError -> String
typeErrorMessage = \case
  TypeMismatch _ left right ->
    let (a, b) = renderBoth left right
     in "cannot match " <> a <> " with " <> b <> rigidNote (rigidIn left <> rigidIn right)
  RowMismatch _ left right ->
    let (a, b) = renderBothRows left right
     in "cannot match the effects " <> a <> " with " <> b
  OccursCheck {} -> "cannot build an infinite type"
  RowOccursCheck {} -> "cannot build an infinite effect row"
  RecursiveRow {} -> "cannot build an infinite effect row"
  MissingLabel _ (Effect label) _ -> "the effect " <> label <> " is not available here"
  UnboundVariable _ (Identifier identifier) ->
    "the variable " <> identifier <> " is not in scope"
  NoSuchField _ (Label name) recordType ->
    "there is no field " <> name <> " in " <> renderOne recordType
  NotARecord _ (Label name) other ->
    "cannot read the field " <> name <> " of " <> renderOne other
  NotAVariant _ other -> "cannot match on " <> renderOne other <> ", it is not a variant"
  NotComparable _ (TypeVar _) ->
    "== has to know what it compares, and the type is not known here"
  NotComparable _ (TypeRigid (TyVar name) _) ->
    "== cannot compare " <> name <> ", because the operation says it is any type"
  NotComparable _ other ->
    "== cannot compare "
      <> renderOne other
      <> ". It walks a record and a variant, but a function has no answer"
      <> " and an open one does not say what it holds"
  UnknownCase _ (Label name) -> "no variant declares the case " <> name
  UnknownType _ (TyName name) -> "no type named " <> name <> " is declared"
  UnknownOperation _ (Operation operation) ->
    "no effect declares the operation " <> operation
  PolymorphicBoundaryEffect _ (Effect label) ->
    "the effect " <> label <> " is polymorphic, so it cannot be an import"
  SignatureTooGeneral _ (TyVar wrote) got ->
    "the signature says "
      <> wrote
      <> ", which is any type, but the body needs "
      <> renderOne got
      <> " there"
  SignatureVariableTied _ (TyVar wrote) ->
    "the signature says "
      <> wrote
      <> " is any type, but the body ties it to one the signature already has"
  RigidEscapes _ (TyVar name) ->
    "the operation says "
      <> name
      <> " is any type, so it cannot leave the clause that handles it"
  where
    rigidIn = \case
      TypeRigid (TyVar name) _ -> [name]
      _ -> []
    rigidNote = \case
      [] -> ""
      (name : _) ->
        ". The operation says "
          <> name
          <> " is any type, so the clause cannot choose one"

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
  TypeRigid (TyVar name) _ -> name
  TypeInt -> "int"
  TypeBool -> "bool"
  TypeString -> "string"
  TypeRecord fields tailVar ->
    "{"
      <> intercalate ", " [name <> ": " <> renderType names ty | (Label name, ty) <- fields]
      <> maybe "" (\var -> " | " <> M.findWithDefault "?" var typeNames) tailVar
      <> "}"
  TypeVariant cases tailVar ->
    "<"
      <> intercalate ", " [name <> ": " <> renderType names ty | (Label name, ty) <- cases]
      <> maybe "" (\var -> " | " <> M.findWithDefault "?" var typeNames) tailVar
      <> ">"
  TypeNamed (TyName name) [] -> name
  TypeNamed (TyName name) args ->
    name <> "<" <> intercalate ", " (map (renderType names) args) <> ">"
  TypeUnit -> "unit"
  TypeFun from row to ->
    renderAtom names from <> arrow names row <> renderType names to

-- | An arrow on the left of an arrow needs brackets.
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
          | null args = label
          | otherwise =
              label
                <> "<"
                <> intercalate ", " (map (renderType names) args)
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
  TypeRecord fields tailVar ->
    concatMap (typeVarsInOrder . snd) fields <> maybe [] pure tailVar
  TypeVariant cases tailVar ->
    concatMap (typeVarsInOrder . snd) cases <> maybe [] pure tailVar
  TypeNamed _ args -> concatMap typeVarsInOrder args
  TypeUnit -> []
  TypeFun from row to ->
    typeVarsInOrder from <> typeVarsOfRowInOrder row <> typeVarsInOrder to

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
  TypeRecord fields _ -> concatMap (rowVarsOfTypeInOrder . snd) fields
  TypeVariant cases _ -> concatMap (rowVarsOfTypeInOrder . snd) cases
  TypeNamed _ args -> concatMap rowVarsOfTypeInOrder args
  TypeUnit -> []
  TypeFun from row to ->
    rowVarsOfTypeInOrder from <> rowVarsInOrder row <> rowVarsOfTypeInOrder to

rowVarsInOrder :: Row -> [RowVarId]
rowVarsInOrder = \case
  RowEmpty -> []
  RowVar var -> [var]
  RowExtend _ _ rest -> rowVarsInOrder rest
