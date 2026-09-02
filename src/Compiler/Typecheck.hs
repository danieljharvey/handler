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
    toSurface,
    renderTypeError,
  )
where

import Compiler.Typecheck.Types
import Compiler.Typecheck.Unify (rewriteRow, rowTail, unify, unifyRow)
import Compiler.Types
import Control.Monad (unless)
import Data.List (intercalate, nub)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)

-------------------------------------------------------------------------------
-- environments
-------------------------------------------------------------------------------

-- | What a variable stands for. A lambda parameter holds a 'mono' scheme, a
-- let binding of a value holds a generalised one.
type TypeEnv = M.Map Identifier Scheme

-- | The signature of one operation, and the effect that declares it.
data OpInfo = OpInfo
  { oiEffect :: Effect,
    oiParam :: Ty,
    oiResult :: Ty
  }

-- | Operation names are unique across all effects, so one map serves.
type OpEnv = M.Map Operation OpInfo

-- | One case of a variant: what it carries, and the whole variant it belongs
-- to. Case names are unique across all variants, for the same reason
-- operation names are.
type CaseEnv = M.Map Label (Ty, [(Label, Ty)])

-- | Everything the declarations say. Passed around as one thing, because
-- every rule that needs one of these may need the other.
data Decls = Decls
  { declOps :: OpEnv,
    declCases :: CaseEnv
  }

caseEnv :: [TypeDecl] -> CaseEnv
caseEnv types =
  M.fromList
    [ (name, (payload, cases))
    | TypeDecl _ _ (TVariant cases) <- types,
      (name, payload) <- cases
    ]

operationEnv :: [EffectDecl] -> OpEnv
operationEnv decls =
  M.fromList
    [ (opName sig, OpInfo (edName decl) (opParam sig) (opResult sig))
    | decl <- decls,
      sig <- edOps decl
    ]

-- | The effects whose signatures mention a type variable.
--
-- Such an effect cannot be an import, because the host cannot make a value of
-- unknown type. It must be handled inside the program.
polymorphicEffects :: [EffectDecl] -> S.Set Effect
polymorphicEffects decls =
  S.fromList
    [ edName decl
    | decl <- decls,
      sig <- edOps decl,
      not (S.null (surfaceVars (opParam sig) <> surfaceVars (opResult sig)))
    ]

surfaceVars :: Ty -> S.Set TyVar
surfaceVars = \case
  TInt -> mempty
  TBool -> mempty
  TString -> mempty
  TRecord fields -> foldMap (surfaceVars . snd) fields
  TVariant cases -> foldMap (surfaceVars . snd) cases
  TNamed _ -> mempty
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
  TypeInt -> mempty
  TypeBool -> mempty
  TypeString -> mempty
  TypeRecord fields -> foldMap (typeFree . snd) fields
  TypeVariant cases -> foldMap (typeFree . snd) cases
  TypeNamed _ -> mempty
  TypeUnit -> mempty
  TypeFun from _ to -> typeFree from <> typeFree to

rowFreeOfType :: Type -> S.Set RowVarId
rowFreeOfType = \case
  TypeVar _ -> mempty
  TypeInt -> mempty
  TypeBool -> mempty
  TypeString -> mempty
  TypeRecord fields -> foldMap (rowFreeOfType . snd) fields
  TypeVariant cases -> foldMap (rowFreeOfType . snd) cases
  TypeNamed _ -> mempty
  TypeUnit -> mempty
  TypeFun from row to -> rowFreeOfType from <> rowFree row <> rowFreeOfType to

rowFree :: Row -> S.Set RowVarId
rowFree = \case
  RowEmpty -> mempty
  RowVar var -> S.singleton var
  RowExtend _ rest -> rowFree rest

-------------------------------------------------------------------------------
-- signatures
-------------------------------------------------------------------------------

-- | Read one operation's parameter and result type.
--
-- A signature may be polymorphic, as in @fail : unit -> a@. Both halves share
-- one assignment, so the same name means the same variable, and a fresh
-- assignment is made at every use.
instantiateOp :: OpInfo -> Infer (Type, Type)
instantiateOp info = do
  let names = S.toList (surfaceVars (oiParam info) <> surfaceVars (oiResult info))
  pairs <- traverse (\name -> (,) name <$> freshType) names
  let assign = M.fromList pairs
  (,) <$> fromSurface assign (oiParam info) <*> fromSurface assign (oiResult info)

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
  TypeRecord fields ->
    TRecord <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) fields
  TypeVariant cases ->
    TVariant <$> traverse (\(name, ty) -> (,) name <$> toSurface ty) cases
  TypeNamed name -> Just (TNamed name)
  _ -> Nothing

-------------------------------------------------------------------------------
-- inference
-------------------------------------------------------------------------------

-- | Typecheck a program. The effects in the result are the ones it does not
-- handle, which is what phase 6 turns into imports.
typecheck :: Program Span -> Either TypeError (Type, [Effect])
typecheck program = runInfer (typeTable (pTypes program)) $ do
  let ops =
        Decls
          { declOps = operationEnv (pDecls program),
            declCases = caseEnv (pTypes program)
          }
      polymorphic = polymorphicEffects (pDecls program)
      ann = exprAnn (pBody program)
  (ty, row) <- infer ops mempty (pBody program)
  closeRow row
  imports <- nub . rowLabels <$> zonkRow row
  mapM_ (boundaryCheck ann polymorphic) imports
  (,) <$> zonkType ty <*> pure imports
  where
    boundaryCheck ann polymorphic label
      | S.member label polymorphic = throwType (PolymorphicBoundaryEffect ann label)
      | otherwise = pure ()

-- | Close the one open tail left at the top level. Every effect the program
-- performs is then a label in the row, and nothing else is.
closeRow :: Row -> Infer ()
closeRow row = do
  row' <- zonkRow row
  maybe (pure ()) (\var -> extendSubst (singleRow var RowEmpty)) (rowTail row')

rowLabels :: Row -> [Effect]
rowLabels = \case
  RowEmpty -> []
  RowVar _ -> []
  RowExtend label rest -> label : rowLabels rest

-- | The type of an expression, and the effects one evaluation of it performs.
infer :: Decls -> TypeEnv -> Expr Span -> Infer (Type, Row)
infer ops env (Expr ann body) = case body of
  Lit (LInt _) -> (,) TypeInt <$> freshRow
  Lit (LBool _) -> (,) TypeBool <$> freshRow
  Lit (LString _) -> (,) TypeString <$> freshRow
  Lit LUnit -> (,) TypeUnit <$> freshRow
  Var identifier -> case M.lookup identifier env of
    Nothing -> throwType (UnboundVariable ann identifier)
    Just scheme -> (,) <$> instantiate scheme <*> freshRow
  -- The body's row moves onto the arrow. Making the closure performs nothing,
  -- so the lambda itself gets a fresh open row.
  Lambda identifier lambdaBody -> do
    param <- freshType
    (result, row) <- infer ops (M.insert identifier (mono param) env) lambdaBody
    (,) (TypeFun param row result) <$> freshRow
  App fn arg -> inferApp ops env ann fn arg
  -- The fields run left to right, as written, but the type sorts them, so
  -- @{x = 1, y = 2}@ and @{y = 2, x = 1}@ are the same record.
  Record fields -> do
    row <- freshRow
    typed <- traverse (inferField ops env row) fields
    pure (TypeRecord (sortFields typed), row)
  -- A closed record, so the record's type has to be known here. There is no
  -- row variable yet, which is why @\r -> r.x@ does not typecheck.
  -- Which variant a case belongs to is looked up, not inferred, because a
  -- closed variant cannot be worked out from one case.
  Variant name payload -> case M.lookup name (declCases ops) of
    Nothing -> throwType (UnknownCase ann name)
    Just (carries, cases) -> do
      (payloadType, row) <- infer ops env payload
      expected <- fromSurface mempty carries
      unify (exprAnn payload) expected payloadType
      whole <- traverse (\(c, ty) -> (,) c <$> fromSurface mempty ty) cases
      pure (TypeVariant (sortFields whole), row)
  -- Every arm answers the same type and runs in the same row. The resolve
  -- pass already checked that the arms are exactly the variant's cases.
  -- The arms say which variant this is, the same way a constructor does. So
  -- @\r -> match r with { Ok n -> ..; Err e -> .. }@ works, even though a
  -- closed variant cannot be worked out from the subject alone.
  Match subject arms -> do
    (subjectType, row) <- infer ops env subject
    expected <- variantOfArms ops (exprAnn subject) arms
    unify (exprAnn subject) expected subjectType
    case expected of
      TypeVariant cases -> do
        answer <- freshType
        mapM_ (inferArm ops env cases row answer) arms
        pure (answer, row)
      other -> throwType (NotAVariant (exprAnn subject) other)
  Field record name -> do
    (recordType, row) <- infer ops env record
    recordType' <- shapeOf ann recordType
    case recordType' of
      TypeRecord fields -> case lookup name fields of
        Just fieldType -> pure (fieldType, row)
        Nothing -> throwType (NoSuchField ann name recordType')
      other -> throwType (NotARecord ann name other)
  -- Both operands share one type. The operator decides what comes back.
  Prim op left right -> do
    (leftType, leftRow) <- infer ops env left
    (rightType, rightRow) <- infer ops env right
    case primOperandType op of
      -- The operator names the type it takes, so both operands match it.
      Just surface -> do
        operand <- fromSurface mempty surface
        unify (exprAnn left) operand leftType
        unify (exprAnn right) operand rightType
      -- @==@ takes the type it is given, so the operands match each other.
      -- Which type that is has to be known here, the way a field read has to
      -- know its record.
      Nothing -> do
        unify (exprAnn right) leftType rightType
        shape <- shapeOf ann leftType
        unless (comparable shape) (throwType (NotComparable ann shape))
    row <- freshRow
    unifyRow ann leftRow row
    unifyRow ann rightRow row
    result <- fromSurface mempty (primResultType op)
    pure (result, row)
  -- One branch runs, but either may, so both share a type and a row.
  If condition this that -> do
    (conditionType, conditionRow) <- infer ops env condition
    unify (exprAnn condition) TypeBool conditionType
    (thisType, thisRow) <- infer ops env this
    (thatType, thatRow) <- infer ops env that
    unify (exprAnn that) thisType thatType
    row <- freshRow
    unifyRow ann conditionRow row
    unifyRow ann thisRow row
    unifyRow ann thatRow row
    pure (thisType, row)
  Let identifier bound letBody -> do
    (boundType, boundRow) <- infer ops env bound
    -- Generalise values only. That is the syntactic value restriction.
    scheme <-
      if isValue bound
        then generalise env boundType
        else pure (mono boundType)
    (result, row) <- infer ops (M.insert identifier scheme env) letBody
    unifyRow ann boundRow row
    pure (result, row)
  -- The label comes from the declaration, not from the field the parser
  -- filled in. Both read the same table, and this way the row and the
  -- signature cannot disagree.
  -- Recursion is monomorphic inside the function and general outside it. The
  -- bound value is a lambda, so generalising keeps the value restriction.
  LetRec name param lambdaBody letBody -> do
    paramType <- freshType
    resultType <- freshType
    lambdaRow <- freshRow
    let self = TypeFun paramType lambdaRow resultType
        inner =
          M.insert param (mono paramType)
            . M.insert name (mono self)
            $ env
    (bodyType, bodyRow) <- infer ops inner lambdaBody
    unify (exprAnn lambdaBody) resultType bodyType
    unifyRow (exprAnn lambdaBody) lambdaRow bodyRow
    scheme <- generalise env self
    infer ops (M.insert name scheme env) letBody
  Perform _ operation arg -> case M.lookup operation (declOps ops) of
    Nothing -> throwType (UnknownOperation ann operation)
    Just info -> do
      (param, result) <- instantiateOp info
      (argType, argRow) <- infer ops env arg
      unify (exprAnn arg) param argType
      row <- freshRow
      unifyRow ann argRow row
      -- The row must carry the effect's label. An open tail grows to take it.
      _ <- rewriteRow ann (oiEffect info) row
      pure (result, row)
  Handle handleBody handler -> inferHandle ops env handler handleBody

-- | Look under any names until a shape appears.
--
-- A type that mentions itself is guarded, so its name stands for a record or
-- a variant and one step is enough. An unguarded one never gets here: the
-- parser rejects it.
shapeOf :: Span -> Type -> Infer Type
shapeOf ann ty = do
  ty' <- zonkType ty
  case ty' of
    TypeNamed name -> do
      found <- unfold name
      maybe (throwType (UnknownType ann name)) (shapeOf ann) found
    other -> pure other

-- | What @==@ compares. Every one of these is one word at runtime, or a
-- string, which the machines already know how to compare.
--
-- A record and a variant are left out because comparing one is a walk, and
-- nothing after the typechecker knows a value's shape. A function is left
-- out because no machine can answer.
comparable :: Type -> Bool
comparable = \case
  TypeInt -> True
  TypeBool -> True
  TypeString -> True
  TypeUnit -> True
  _ -> False

-- | The whole variant an arm's case belongs to.
variantOfArms :: Decls -> Span -> [Arm (Expr Span)] -> Infer Type
variantOfArms ops ann arms = case arms of
  [] -> throwType (NotAVariant ann TypeUnit)
  (first : _) -> case M.lookup (armCase first) (declCases ops) of
    Nothing -> throwType (UnknownCase ann (armCase first))
    Just (_, cases) -> do
      whole <- traverse (\(c, ty) -> (,) c <$> fromSurface mempty ty) cases
      pure (TypeVariant (sortFields whole))

-- | One arm of a match. It binds the case's payload and answers the type
-- every arm answers.
inferArm ::
  Decls ->
  TypeEnv ->
  [(Label, Type)] ->
  Row ->
  Type ->
  Arm (Expr Span) ->
  Infer ()
inferArm ops env cases row answer arm = case lookup (armCase arm) cases of
  Nothing -> throwType (UnknownCase (exprAnn (armBody arm)) (armCase arm))
  Just carries -> do
    let bound = M.insert (armBind arm) (mono carries) env
    (armType, armRow) <- infer ops bound (armBody arm)
    unify (exprAnn (armBody arm)) answer armType
    unifyRow (exprAnn (armBody arm)) armRow row

-- | One field of a record, in the row the whole record runs in.
inferField ::
  Decls -> TypeEnv -> Row -> (Label, Expr Span) -> Infer (Label, Type)
inferField ops env row (name, expr) = do
  (fieldType, fieldRow) <- infer ops env expr
  unifyRow (exprAnn expr) fieldRow row
  pure (name, fieldType)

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
inferApp :: Decls -> TypeEnv -> Span -> Expr Span -> Expr Span -> Infer (Type, Row)
inferApp ops env ann fn arg = do
  (fnType, fnRow) <- infer ops env fn
  (argType, argRow) <- infer ops env arg
  result <- freshType
  row <- freshRow
  fnType' <- zonkType fnType
  case fnType' of
    TypeFun param callRow returned -> do
      unify (exprAnn arg) param argType
      unifyRow ann callRow row
      unify ann returned result
    other -> unify (exprAnn fn) other (TypeFun argType row result)
  unifyRow ann fnRow row
  unifyRow ann argRow row
  pure (result, row)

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
inferHandle :: Decls -> TypeEnv -> Handler (Expr Span) -> Expr Span -> Infer (Type, Row)
inferHandle ops env handler handleBody = do
  residual <- freshRow
  (bodyType, bodyRow) <- infer ops env handleBody
  unifyRow (exprAnn handleBody) bodyRow (RowExtend (hEffect handler) residual)
  answer <- freshType
  case hReturn handler of
    -- No return clause means the implicit @return x -> x@.
    Nothing -> unify (exprAnn handleBody) bodyType answer
    Just (identifier, returnBody) -> do
      (returnType, returnRow) <- infer ops (M.insert identifier (mono bodyType) env) returnBody
      unify (exprAnn returnBody) answer returnType
      unifyRow (exprAnn returnBody) returnRow residual
  mapM_ (inferClause ops env residual answer) (hClauses handler)
  pure (answer, residual)

inferClause :: Decls -> TypeEnv -> Row -> Type -> Clause (Expr Span) -> Infer ()
inferClause ops env residual answer clause =
  case M.lookup (cOperation clause) (declOps ops) of
    Nothing -> throwType (UnknownOperation ann (cOperation clause))
    Just info -> do
      (param, result) <- instantiateOp info
      let bound =
            M.insert (cParam clause) (mono param)
              . M.insert (cContinuation clause) (mono (TypeFun result residual answer))
              $ env
      (clauseType, clauseRow) <- infer ops bound (cBody clause)
      unify ann answer clauseType
      unifyRow ann clauseRow residual
  where
    ann = exprAnn (cBody clause)

-------------------------------------------------------------------------------
-- rendering
-------------------------------------------------------------------------------

renderTypeError :: Text -> TypeError -> String
renderTypeError source err =
  renderPosition source (typeErrorSpan err) <> ": " <> typeErrorMessage err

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

typeErrorMessage :: TypeError -> String
typeErrorMessage = \case
  TypeMismatch _ left right ->
    let (a, b) = renderBoth left right in "cannot match " <> a <> " with " <> b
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
  NotComparable _ other ->
    "== cannot compare " <> renderOne other <> ", it compares two scalars"
  UnknownCase _ (Label name) -> "no variant declares the case " <> name
  UnknownType _ (TyName name) -> "no type named " <> name <> " is declared"
  UnknownOperation _ (Operation operation) ->
    "no effect declares the operation " <> operation
  PolymorphicBoundaryEffect _ (Effect label) ->
    "the effect " <> label <> " is polymorphic, so it cannot be an import"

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
  TypeInt -> "int"
  TypeBool -> "bool"
  TypeString -> "string"
  TypeRecord fields ->
    "{"
      <> intercalate ", " [name <> " : " <> renderType names ty | (Label name, ty) <- fields]
      <> "}"
  TypeVariant cases ->
    "<"
      <> intercalate ", " [name <> " : " <> renderType names ty | (Label name, ty) <- cases]
      <> ">"
  TypeNamed (TyName name) -> name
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
  RowExtend (Effect label) rest -> case renderRow names rest of
    "" -> label
    shown -> label <> ", " <> shown

typeVarsInOrder :: Type -> [TypeVarId]
typeVarsInOrder = \case
  TypeVar var -> [var]
  TypeInt -> []
  TypeBool -> []
  TypeString -> []
  TypeRecord fields -> concatMap (typeVarsInOrder . snd) fields
  TypeVariant cases -> concatMap (typeVarsInOrder . snd) cases
  TypeNamed _ -> []
  TypeUnit -> []
  TypeFun from _ to -> typeVarsInOrder from <> typeVarsInOrder to

rowVarsOfTypeInOrder :: Type -> [RowVarId]
rowVarsOfTypeInOrder = \case
  TypeVar _ -> []
  TypeInt -> []
  TypeBool -> []
  TypeString -> []
  TypeRecord fields -> concatMap (rowVarsOfTypeInOrder . snd) fields
  TypeVariant cases -> concatMap (rowVarsOfTypeInOrder . snd) cases
  TypeNamed _ -> []
  TypeUnit -> []
  TypeFun from row to ->
    rowVarsOfTypeInOrder from <> rowVarsInOrder row <> rowVarsOfTypeInOrder to

rowVarsInOrder :: Row -> [RowVarId]
rowVarsInOrder = \case
  RowEmpty -> []
  RowVar var -> [var]
  RowExtend _ rest -> rowVarsInOrder rest
