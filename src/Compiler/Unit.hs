-- | A program cut into units, and the hash that names each one.
--
-- A unit is what work is done once for: each group of types that mention each
-- other, each effect, and each top-level binding that runs nothing when it is
-- bound. What is left is the entry point.
--
-- A unit's hash is of its tree with every span removed, plus the hash of
-- every unit it names. So a blank line above a unit does not change it, and
-- an edit to a unit changes it and everything that names it, and nothing
-- else. See "Work done once, by hash" in the roadmap.
module Compiler.Unit
  ( Unit (..),
    UnitBody (..),
    UnitId (..),
    Ref (..),
    Units (..),
    UnitHash,
    renderHash,
    splitUnits,
    unitHashes,
    unitDefines,
    freeVars,
    runsNothing,
  )
where

import Compiler.Types
import Crypto.Hash.SHA256 qualified as SHA256
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Numeric (showHex)

-- | Where a unit is in 'unitList'. Every unit a unit names comes before it.
newtype UnitId = UnitId Int
  deriving newtype (Eq, Ord, Show)

-- | A name one unit uses to reach another. Values, types and effects are
-- three namespaces, so one name can be in each.
data Ref
  = RefValue Identifier
  | RefType TyName
  | RefEffect Effect
  deriving (Eq, Ord, Show)

data UnitBody a
  = -- | Types that mention each other, directly or through others. A type
    -- that mentions only itself is a group of one.
    UnitTypes [TypeDecl]
  | UnitEffect EffectDecl
  | UnitValue Identifier (Maybe Ty) (Expr a)
  | UnitGroup [RecBinding (Expr a)]
  deriving (Eq, Show, Functor)

data Unit a = Unit
  { unitBody :: UnitBody a,
    -- | Every name the body uses that another unit binds, and which one.
    unitUses :: M.Map Ref UnitId
  }
  deriving (Eq, Show, Functor)

data Units a = Units
  { unitList :: [Unit a],
    -- | The rest of the program's block, after the last unit.
    unitEntry :: Expr a,
    unitEntryUses :: M.Map Ref UnitId
  }
  deriving (Eq, Show)

-- | The names a unit binds.
unitDefines :: UnitBody a -> [Ref]
unitDefines = \case
  UnitTypes decls -> map (RefType . tdName) decls
  UnitEffect decl -> [RefEffect (edName decl)]
  UnitValue name _ _ -> [RefValue name]
  UnitGroup group -> map (RefValue . rbName) group

-------------------------------------------------------------------------------
-- cutting
-------------------------------------------------------------------------------

-- | Cut a program that has already been resolved into units.
--
-- Types come first, a group at a time with what a group mentions before it.
-- Then the effects, then the bindings at the head of the program's block, in
-- the order they were written.
--
-- Only the head of the block: the first statement that runs something ends
-- it, and the rest is the entry point. A binding after that statement could
-- still be a unit, but taking it out would mean rewriting the block around
-- it, and nothing needs that yet.
splitUnits :: Program a -> Units a
splitUnits program = Units (reverse built) entry entryUses
  where
    caseTypes = declaredCases (pTypes program)
    typeGroups = map flattenSCC (stronglyConnComp (map typeNode (pTypes program)))
    typeNode decl =
      (decl, tdName decl, S.toList (tyNames (tdType decl)))
    declUnits =
      [UnitTypes group | group <- typeGroups]
        <> [UnitEffect decl | decl <- pDecls program]
    -- Types and effects are in scope everywhere, so they are placed first
    -- and seen by all.
    (declsBuilt, declScope) = foldl' place ([], M.empty) declUnits
    place (done, scope) body =
      let here = UnitId (length done)
          unit = Unit body (usesOf caseTypes scope body)
       in (unit : done, foldr (\ref -> M.insert ref here) scope (unitDefines body))
    (built, entry, entryScope) = values declsBuilt declScope (pBody program)
    entryUses = usesOfExpr caseTypes entryScope entry

    values done scope expr@(Expr _ body) = case body of
      Let name signature bound rest
        | runsNothing bound -> next (UnitValue name signature bound) rest
      LetRec group rest -> next (UnitGroup group) rest
      _ -> (done, expr, scope)
      where
        next unitBody' rest =
          let (done', scope') = place (done, scope) unitBody'
           in values done' scope' rest

-- | Which declared type each case belongs to. A case nothing declares is not
-- here, and names no unit.
declaredCases :: [TypeDecl] -> M.Map Label TyName
declaredCases decls =
  M.fromList
    [ (label, tdName decl)
    | decl <- decls,
      TVariant cases <- [tdType decl],
      (label, _) <- cases
    ]

usesOf :: M.Map Label TyName -> M.Map Ref UnitId -> UnitBody a -> M.Map Ref UnitId
usesOf caseTypes scope = \case
  -- A group's own names are not in scope yet, so they resolve to nothing.
  UnitTypes decls -> resolve scope (S.map RefType (foldMap (tyNames . tdType) decls))
  UnitEffect decl ->
    let params = S.fromList (map paramName (edParams decl))
     in resolve
          scope
          ( S.map
              RefType
              ( foldMap (\op -> tyNames (opParam op) <> tyNames (opResult op)) (edOps decl)
                  `S.difference` params
              )
          )
  UnitValue _ signature bound ->
    usesOfExpr caseTypes scope bound <> resolve scope (S.map RefType (foldMap tyNames signature))
  -- The group's own names reach the group, not an earlier unit of the same
  -- name, so they are taken out of scope first.
  UnitGroup group ->
    let inner = foldr (M.delete . RefValue . rbName) scope group
     in foldMap
          ( \binding ->
              usesOfParts
                caseTypes
                inner
                (S.delete (rbParam binding) (freeVars (rbBody binding)))
                (mentions (rbBody binding))
                <> resolve scope (S.map RefType (foldMap tyNames (rbSignature binding)))
          )
          group
  where
    paramName (TyVar name) = TyName name

usesOfExpr :: M.Map Label TyName -> M.Map Ref UnitId -> Expr a -> M.Map Ref UnitId
usesOfExpr caseTypes scope expr = usesOfParts caseTypes scope (freeVars expr) (mentions expr)

-- | A case names the type that declares it.
usesOfParts ::
  M.Map Label TyName ->
  M.Map Ref UnitId ->
  S.Set Identifier ->
  (S.Set Effect, S.Set Label, S.Set TyName) ->
  M.Map Ref UnitId
usesOfParts caseTypes scope free (effects, cases, types) =
  resolve scope $
    S.map RefValue free
      <> S.map RefEffect effects
      <> S.map RefType (types <> S.fromList (M.elems (M.restrictKeys caseTypes cases)))

-- | Keep the names some unit binds, with the unit that binds them.
resolve :: M.Map Ref UnitId -> S.Set Ref -> M.Map Ref UnitId
resolve scope refs = M.restrictKeys scope refs

-- | The effects, the cases and the declared types an expression names.
mentions :: Expr a -> (S.Set Effect, S.Set Label, S.Set TyName)
mentions (Expr _ body) =
  here <> foldMap mentions body
  where
    here = case body of
      Perform effect _ _ -> (S.singleton effect, mempty, mempty)
      Handle _ handler -> (S.singleton (hEffect handler), mempty, mempty)
      Variant label _ -> (mempty, S.singleton label, mempty)
      Match _ arms -> (mempty, S.fromList (map armCase arms), mempty)
      Let _ signature _ _ -> (mempty, mempty, foldMap tyNames signature)
      LetRec group _ -> (mempty, mempty, foldMap (foldMap tyNames . rbSignature) group)
      _ -> mempty

-- | The declared names a written type mentions.
tyNames :: Ty -> S.Set TyName
tyNames = \case
  TRecord fields -> foldMap (tyNames . snd) fields
  TVariant cases -> foldMap (tyNames . snd) cases
  TNamed name args -> S.insert name (foldMap tyNames args)
  TFun from to -> tyNames from <> tyNames to
  TInt -> mempty
  TBool -> mempty
  TString -> mempty
  TUnit -> mempty
  TVar _ -> mempty

-- | The names an expression uses and does not bind.
freeVars :: Expr a -> S.Set Identifier
freeVars (Expr _ body) = case body of
  Var name -> S.singleton name
  Lambda param inner -> S.delete param (freeVars inner)
  Let name _ bound rest -> freeVars bound <> S.delete name (freeVars rest)
  -- Every name of the group is in scope in every body and in the rest. Each
  -- parameter is in scope in its own body alone.
  LetRec group rest ->
    foldr
      (S.delete . rbName)
      (foldMap (\b -> S.delete (rbParam b) (freeVars (rbBody b))) group <> freeVars rest)
      group
  Match subject arms ->
    freeVars subject <> foldMap (\arm -> S.delete (armBind arm) (freeVars (armBody arm))) arms
  -- The first value is worked out outside the handler, so the name it is
  -- held under is not in scope there. It is in every clause and the return
  -- clause.
  Handle handled handler ->
    freeVars handled
      <> foldMap (freeVars . snd) (hState handler)
      <> maybe id (S.delete . fst) (hState handler) (inside handler)
  other -> foldMap freeVars other
  where
    inside handler =
      foldMap (\(name, e) -> S.delete name (freeVars e)) (hReturn handler)
        <> foldMap
          (\c -> S.delete (cParam c) (S.delete (cContinuation c) (freeVars (cBody c))))
          (hClauses handler)

-- | Whether binding this runs nothing: no call, no perform and no handle,
-- outside a lambda. Then it cannot perform and cannot fail to stop, so it
-- is the same value wherever and whenever it is bound.
--
-- The operators are in: every one is total, because dividing by zero is
-- zero. A call is out even when the function performs nothing, because
-- saying so needs the typechecker and this runs before it.
runsNothing :: Expr a -> Bool
runsNothing (Expr _ body) = case body of
  Lambda _ _ -> True
  App _ _ -> False
  Perform {} -> False
  Handle _ _ -> False
  -- The bindings of a group are functions, so only the rest runs.
  LetRec _ rest -> runsNothing rest
  other -> all runsNothing other

-------------------------------------------------------------------------------
-- hashing
-------------------------------------------------------------------------------

-- | A SHA-256 hash.
newtype UnitHash = UnitHash ByteString
  deriving newtype (Eq, Ord)

instance Show UnitHash where
  show = renderHash

-- | The hash as lower-case hex.
renderHash :: UnitHash -> String
renderHash (UnitHash bytes) = concatMap byte (BS.unpack bytes)
  where
    byte b = let digits = showHex b "" in replicate (2 - length digits) '0' <> digits

-- | The hash of every unit, in order, and of the entry point.
--
-- What is hashed is the unit's tree as 'show' writes it, with every span
-- removed, then each name it uses beside the hash of the unit that binds it.
-- The name is in there as well as the hash, because the tree reaches the
-- unit by that name. A unit only names units before it, so one pass in
-- order has every hash it needs.
unitHashes :: Units a -> ([UnitHash], UnitHash)
unitHashes units =
  ( M.elems known,
    let entry = () <$ unitEntry units
        rename = numbered (exprIds entry)
     in hashWith known "entry" (show (renameExpr rename entry)) rename (unitEntryUses units)
  )
  where
    known = foldl' add M.empty (zip [0 ..] (unitList units))
    add done (i, unit) =
      let body = stripBody (unitBody unit)
          rename = numbered (bodyIds body)
       in M.insert
            (UnitId i)
            (hashWith done "unit" (show (renameBody rename body)) rename (unitUses unit))
            done
    hashWith done kind text rename uses =
      UnitHash . SHA256.hash . TE.encodeUtf8 . T.pack $
        kind
          <> "\n"
          <> text
          <> concat
            [ "\n" <> show (renameRef rename ref) <> " " <> maybe "?" renderHash (M.lookup unitId done)
            | (ref, unitId) <- M.toList uses
            ]
    renameRef rename = \case
      RefValue name -> RefValue (rename name)
      other -> other

-- | The body with no spans: none on the tree, and none on a declaration.
stripBody :: UnitBody a -> UnitBody ()
stripBody body = case () <$ body of
  UnitTypes decls -> UnitTypes [decl {tdSpan = noSpan} | decl <- decls]
  UnitEffect decl ->
    UnitEffect decl {edSpan = noSpan, edOps = [op {opSpan = noSpan} | op <- edOps decl]}
  other -> other
  where
    noSpan = Span 0 0

-------------------------------------------------------------------------------
-- the names the parser made up
-------------------------------------------------------------------------------

-- | Number the names the parser made up, from zero, in the order the tree
-- meets them.
--
-- The parser names a pattern's binder after where the pattern starts, as
-- @$123@. That is unique, which is all the machines need, but it is a
-- position, so a blank line above would change every one of them. Inside
-- one unit the order the tree meets them in is fixed by the tree alone.
--
-- Nothing else is renamed. A name the source wrote is part of what the unit
-- says.
numbered :: [Identifier] -> Identifier -> Identifier
numbered seen = \name -> M.findWithDefault name name table
  where
    made = nubOrd [name | name@(Identifier ('$' : _)) <- seen]
    table = M.fromList (zip made [Identifier ('$' : show n) | n <- [(0 :: Int) ..]])
    nubOrd = go S.empty
      where
        go _ [] = []
        go done (x : xs)
          | x `S.member` done = go done xs
          | otherwise = x : go (S.insert x done) xs

-- | Every name in a unit, binders and uses, in the order the tree meets them.
bodyIds :: UnitBody a -> [Identifier]
bodyIds = \case
  UnitValue name _ bound -> name : exprIds bound
  UnitGroup group -> concat [rbName b : rbParam b : exprIds (rbBody b) | b <- group]
  _ -> []

exprIds :: Expr a -> [Identifier]
exprIds (Expr _ body) = here <> foldMap exprIds body
  where
    here = case body of
      Var name -> [name]
      Lambda param _ -> [param]
      Let name _ _ _ -> [name]
      LetRec group _ -> concat [[rbName b, rbParam b] | b <- group]
      Match _ arms -> map armBind arms
      Handle _ handler ->
        foldMap (pure . fst) (hState handler)
          <> foldMap (pure . fst) (hReturn handler)
          <> concat [[cParam c, cContinuation c] | c <- hClauses handler]
      _ -> []

renameBody :: (Identifier -> Identifier) -> UnitBody a -> UnitBody a
renameBody rename = \case
  UnitValue name signature bound -> UnitValue (rename name) signature (renameExpr rename bound)
  UnitGroup group -> UnitGroup (map (renameBinding rename) group)
  other -> other

renameBinding :: (Identifier -> Identifier) -> RecBinding (Expr a) -> RecBinding (Expr a)
renameBinding rename b =
  b {rbName = rename (rbName b), rbParam = rename (rbParam b), rbBody = renameExpr rename (rbBody b)}

renameExpr :: (Identifier -> Identifier) -> Expr a -> Expr a
renameExpr rename (Expr ann body) = Expr ann $ case fmap (renameExpr rename) body of
  Var name -> Var (rename name)
  Lambda param inner -> Lambda (rename param) inner
  Let name signature bound rest -> Let (rename name) signature bound rest
  LetRec group rest ->
    LetRec [b {rbName = rename (rbName b), rbParam = rename (rbParam b)} | b <- group] rest
  Match subject arms -> Match subject [arm {armBind = rename (armBind arm)} | arm <- arms]
  Handle handled handler ->
    Handle
      handled
      handler
        { hState = (\(name, e) -> (rename name, e)) <$> hState handler,
          hReturn = (\(name, e) -> (rename name, e)) <$> hReturn handler,
          hClauses =
            [ c {cParam = rename (cParam c), cContinuation = rename (cContinuation c)}
            | c <- hClauses handler
            ]
        }
  other -> other
