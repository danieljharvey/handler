{-# LANGUAGE OverloadedStrings #-}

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
    hashBytes,
    renderHash,
    hashText,
    hashBuilder,
    testHash,
    encodeBody,
    encodeRef,
    shiftMadeUp,
    renameExpr,
    renameBinding,
    splitUnits,
    splitUnitsWith,
    unitHashes,
    unitDefines,
    freeVars,
    performsNothingWritten,
  )
where

import Compiler.Types
import Crypto.Hash.SHA256 qualified as SHA256
import Data.ByteString (ByteString)
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy.Char8 qualified as BL8
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.Read qualified as TR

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
  | -- | A class, which defines its name and its methods' names.
    UnitClass ClassDecl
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
  -- A use of a method names the class, so its methods are what the class
  -- defines, beside its name.
  UnitClass decl -> RefType (cdName decl) : map (RefValue . msName) (cdMethods decl)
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
splitUnits = splitUnitsWith mempty

-- | 'splitUnits', with names the program uses but does not define, each
-- already given a unit: what a library imports, which was checked in its
-- own file. Their ids are below zero, so none is a unit of this program.
splitUnitsWith :: M.Map Ref UnitId -> Program a -> Units a
splitUnitsWith outside program = Units (reverse built) entry entryUses
  where
    caseTypes =
      Lookups
        (declaredCases (pTypes program))
        [held | i <- pInstances program, held <- inDictionary i : map snd (inMethods i)]
    typeGroups = map flattenSCC (stronglyConnComp (map typeNode (pTypes program)))
    typeNode decl =
      (decl, tdName decl, S.toList (tyNames (tdType decl) <> defaultTypes caseTypes decl))
    declUnits =
      [UnitTypes group | group <- typeGroups]
        <> [UnitEffect decl | decl <- pDecls program]
        <> [UnitClass decl | decl <- pClasses program]
    -- Types and effects are in scope everywhere, so they are placed first
    -- and seen by all.
    -- How many are placed is carried beside them, so placing one costs the
    -- same however many came before.
    (declsBuilt, declScope) = foldl' place ((0, []), outside) declUnits
    place ((count, done), scope) body =
      let here = UnitId count
          unit = Unit body (usesOf caseTypes scope body)
       in ((count + 1, unit : done), foldr (\ref -> M.insert ref here) scope (unitDefines body))
    ((_, built), entry, entryScope) = values declsBuilt declScope (pBody program)
    entryUses = usesOfExpr caseTypes entryScope entry

    values done scope expr@(Expr _ body) = case body of
      Let name signature bound rest
        | performsNothingWritten bound -> next (UnitValue name signature bound) rest
      LetRec group rest -> next (UnitGroup group) rest
      _ -> (done, expr, scope)
      where
        next unitBody' rest =
          let (done', scope') = place (done, scope) unitBody'
           in values done' scope' rest

-- | Which declared type each constructor belongs to: a case, or a record's
-- own name. A case nothing declares is not here, and names no unit.
declaredCases :: [TypeDecl] -> M.Map Label TyName
declaredCases decls =
  M.fromList
    [ (label, tdName decl)
    | decl <- decls,
      (label, _) <- constructors decl
    ]

-- | What a unit needs to know to say which units a name it uses means.
data Lookups = Lookups
  { -- | Which declared type each constructor belongs to.
    lookupCases :: M.Map Label TyName,
    -- | Every instance's bindings: its methods and its dictionary.
    lookupInstances :: [Identifier]
  }

usesOf :: Lookups -> M.Map Ref UnitId -> UnitBody a -> M.Map Ref UnitId
usesOf caseTypes scope = \case
  -- A group's own names are not in scope yet, so they resolve to nothing.
  UnitTypes decls -> resolve scope (S.map RefType (foldMap (\decl -> tyNames (tdType decl) <> defaultTypes caseTypes decl) decls))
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
  UnitClass decl ->
    resolve
      scope
      ( S.map
          RefType
          ( (foldMap (tyNames . msType) (cdMethods decl) <> S.fromList (cdSupers decl))
              `S.difference` S.singleton (paramName (cdParam decl))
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
                (foldr S.delete (freeVars (rbBody binding)) (rbParams binding))
                (mentions (rbBody binding))
                <> resolve scope (S.map RefType (foldMap tyNames (rbSignature binding)))
          )
          group
  where
    paramName (TyVar name) = TyName name

-- | The declared types a type's defaults name: the ones their cases belong
-- to, and the ones their signatures write. So a type comes after what its
-- defaults build, and a change there changes it.
defaultTypes :: Lookups -> TypeDecl -> S.Set TyName
defaultTypes caseTypes decl =
  foldMap
    ( \(_, e) ->
        let (_, cases, types) = mentions e
         in types <> S.fromList (M.elems (M.restrictKeys (lookupCases caseTypes) cases))
    )
    (tdDefaults decl)

usesOfExpr :: Lookups -> M.Map Ref UnitId -> Expr a -> M.Map Ref UnitId
usesOfExpr caseTypes scope expr = usesOfParts caseTypes scope (freeVars expr) (mentions expr)

-- | A case names the type that declares it.
usesOfParts ::
  Lookups ->
  M.Map Ref UnitId ->
  S.Set Identifier ->
  (S.Set Effect, S.Set Label, S.Set TyName) ->
  M.Map Ref UnitId
usesOfParts caseTypes scope free (effects, cases, types) =
  resolve scope $
    S.map RefValue free
      <> S.fromList (map RefValue (lookupInstances caseTypes))
      <> S.map RefEffect effects
      <> S.map RefType (types <> S.fromList (M.elems (M.restrictKeys (lookupCases caseTypes) cases)))
  where

-- Which instance a use of a method or of a binding with a constraint
-- needs is only known once it is typechecked, and nothing written says
-- which bindings have a constraint. So everything uses every instance
-- in scope. That is more than it needs, and it keeps every key right
-- whichever is chosen: an instance that changes changes the key of
-- everything after it.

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
      Lambda params _ -> (mempty, mempty, foldMap (foldMap tyNames . snd) params)
      LetRec group _ -> (mempty, mempty, foldMap (foldMap tyNames . rbSignature) group)
      _ -> mempty

-- | The declared names a written type mentions.
tyNames :: Ty -> S.Set TyName
tyNames = \case
  TRecord fields -> foldMap (tyNames . snd) fields
  TVariant cases -> foldMap (tyNames . snd) cases
  TNamed name args -> S.insert name (foldMap tyNames args)
  TFun from to -> foldMap tyNames from <> tyNames to
  TArray inner -> tyNames inner
  TInt -> mempty
  TBool -> mempty
  TString -> mempty
  TChar -> mempty
  TFloat -> mempty
  TInt64 -> mempty
  TUnit -> mempty
  TVar _ -> mempty
  TApply _ args -> foldMap tyNames args
  -- A constraint names a class, which is a unit the way a type is.
  TConstrained inner constraints -> tyNames inner <> S.fromList (map fst constraints)

-- | The names an expression uses and does not bind.
freeVars :: Expr a -> S.Set Identifier
freeVars (Expr _ body) = case body of
  Var name -> S.singleton name
  Lambda params inner -> foldr (S.delete . fst) (freeVars inner) params
  Let name _ bound rest -> freeVars bound <> S.delete name (freeVars rest)
  -- Every name of the group is in scope in every body and in the rest. Each
  -- parameter is in scope in its own body alone.
  LetRec group rest ->
    foldr
      (S.delete . rbName)
      (foldMap (\b -> foldr S.delete (freeVars (rbBody b)) (rbParams b)) group <> freeVars rest)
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

-- | Whether binding this writes no @perform@ and no @handle@ outside a
-- lambda. Such a binding may be a unit.
--
-- A call is in. Whether the function it calls performs is the
-- typechecker's to say, so a unit that turns out to perform is not checked
-- alone: it and everything after it are checked with the entry point, and
-- a library may not have one at all. So a library can hold a constant built
-- by calling functions, the way @from_list@ builds a table.
performsNothingWritten :: Expr a -> Bool
performsNothingWritten (Expr _ body) = case body of
  Lambda {} -> True
  Perform {} -> False
  Handle _ _ -> False
  -- The bindings of a group are functions, so only the rest runs.
  LetRec _ rest -> performsNothingWritten rest
  other -> all performsNothingWritten other

-------------------------------------------------------------------------------
-- hashing
-------------------------------------------------------------------------------

-- | A SHA-256 hash.
newtype UnitHash = UnitHash ByteString
  deriving newtype (Eq, Ord)

instance Show UnitHash where
  show = renderHash

-- | The hash of any text.
hashText :: String -> UnitHash
hashText = UnitHash . SHA256.hash . TE.encodeUtf8 . T.pack

-- | The hash of an encoding. Every encoding here starts with a byte that
-- says what kind of thing it is.
hashBuilder :: B.Builder -> UnitHash
hashBuilder = UnitHash . SHA256.hashlazy . B.toLazyByteString

-- | The hash's bytes, for a key made of other hashes. Its own length, so
-- what follows it cannot be read as part of it.
hashBytes :: UnitHash -> B.Builder
hashBytes (UnitHash bytes) = B.byteString bytes

-- | The hash as lower-case hex.
--
-- A key names each unit it depends on by this, and every value unit
-- depends on every instance above it, so it is written by the encoder and
-- not a digit at a time.
renderHash :: UnitHash -> String
renderHash (UnitHash bytes) = BL8.unpack (B.toLazyByteString (B.byteStringHex bytes))

-- | The hash of every unit, in order, and of the entry point.
--
-- What is hashed is the unit's tree in the encoding below, with no spans,
-- then each name it uses beside the hash of the unit that binds it. The name
-- is in there as well as the hash, because the tree reaches the unit by that
-- name. A unit only names units before it, so one pass in order has every
-- hash it needs.
unitHashes :: Units a -> ([UnitHash], UnitHash)
unitHashes units =
  ( M.elems known,
    let entry = unitEntry units
        rename = numbered (exprIds entry)
     in hashWith known 'e' (encodeExpr none (renameExpr rename entry)) rename (unitEntryUses units)
  )
  where
    none = const mempty
    known = foldl' add M.empty (zip [0 ..] (unitList units))
    add done (i, unit) =
      let body = stripBody (unitBody unit)
          rename = numbered (bodyIds body)
       in M.insert
            (UnitId i)
            (hashWith done 'u' (encodeBody none (renameBody rename body)) rename (unitUses unit))
            done
    hashWith done kind body rename uses =
      hashBuilder $
        B.char7 kind
          <> body
          <> encList
            ( \(ref, unitId) ->
                encodeRef (renameRef rename ref)
                  <> maybe (B.char7 '?') (\(UnitHash h) -> B.byteString h) (M.lookup unitId done)
            )
            (M.toList uses)
    renameRef rename = \case
      RefValue name -> RefValue (rename name)
      other -> other

-- | The hash of a test: its title and its body, with no spans and the
-- parser's names numbered from zero, the way a unit's are.
testHash :: TestDecl a -> UnitHash
testHash test =
  hashBuilder $
    B.char7 't'
      <> encText (T.pack (testTitle test))
      <> kind (testKind test)
      <> encodeExpr (const mempty) (renameExpr (numbered (exprIds body)) body)
  where
    body = () <$ testBody test
    -- Nothing for a test, so a test's hash is what it was before
    -- properties.
    kind = \case
      Example -> mempty
      property -> encText (T.pack (show property))

-- | The body with no spans: none on the tree, and none on a declaration.
stripBody :: UnitBody a -> UnitBody ()
stripBody body = case () <$ body of
  UnitTypes decls -> UnitTypes [decl {tdSpan = noSpan, tdDocs = noDocs, tdDefaults = [(f, (noSpan <$ e)) | (f, e) <- tdDefaults decl]} | decl <- decls]
  UnitEffect decl ->
    UnitEffect decl {edSpan = noSpan, edOps = [op {opSpan = noSpan} | op <- edOps decl]}
  UnitClass decl ->
    UnitClass decl {cdSpan = noSpan, cdMethods = [m {msSpan = noSpan} | m <- cdMethods decl]}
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
    made = nubOrd [name | name@(Identifier spelled) <- seen, "$" `T.isPrefixOf` spelled]
    table = M.fromList (zip made [Identifier ("$" <> T.pack (show n)) | n <- [(0 :: Int) ..]])
    nubOrd = go S.empty
      where
        go _ [] = []
        go done (x : xs)
          | x `S.member` done = go done xs
          | otherwise = x : go (S.insert x done) xs

-- | Move a name the parser made up by this many bytes, the way its pattern
-- moved. A name the source wrote is left as it is.
--
-- A number counted from a unit's start can be below zero, because a
-- pattern's position is not always after the node that starts the unit, so
-- the sign is read too. What follows the number stays: the typechecker's
-- names for a spread are @$120spread@ and @$120spread0@.
shiftMadeUp :: Int -> Identifier -> Identifier
shiftMadeUp by = \case
  Identifier spelled
    | Just number <- T.stripPrefix "$" spelled,
      Right (at, rest) <- TR.signed TR.decimal number,
      -- The prelude's, which is in no file. See 'Parser.prelude'.
      not (inPrelude at) ->
        Identifier ("$" <> T.pack (show (at + by :: Int)) <> rest)
  name -> name

-- | Every name in a unit, binders and uses, in the order the tree meets them.
bodyIds :: UnitBody a -> [Identifier]
bodyIds = \case
  UnitValue name _ bound -> name : exprIds bound
  UnitGroup group -> concat [rbName b : rbParams b <> exprIds (rbBody b) | b <- group]
  _ -> []

exprIds :: Expr a -> [Identifier]
exprIds (Expr _ body) = here <> foldMap exprIds body
  where
    here = case body of
      Var name -> [name]
      Lambda params _ -> map fst params
      Let name _ _ _ -> [name]
      LetRec group _ -> concat [rbName b : rbParams b | b <- group]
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
  b {rbName = rename (rbName b), rbParams = map rename (rbParams b), rbBody = renameExpr rename (rbBody b)}

renameExpr :: (Identifier -> Identifier) -> Expr a -> Expr a
renameExpr rename (Expr ann body) = Expr ann $ case fmap (renameExpr rename) body of
  Var name -> Var (rename name)
  Lambda params inner -> Lambda [(rename param, said) | (param, said) <- params] inner
  Let name signature bound rest -> Let (rename name) signature bound rest
  LetRec group rest ->
    LetRec [b {rbName = rename (rbName b), rbParams = map rename (rbParams b)} | b <- group] rest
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

-------------------------------------------------------------------------------
-- the encoding that is hashed
-------------------------------------------------------------------------------

-- $encoding
--
-- A tree as bytes, for a hash and nothing else: nothing reads it back. One
-- tag byte for each node, a count before each list, and a length before each
-- name, so two different trees never give the same bytes. 'show' would do
-- the same job, but its record syntax is long, and SHA-256 has to read
-- every byte of it.
--
-- The annotation has its own encoder. A unit's hash writes none, and a key
-- that has to know where things are writes the spans.

encodeBody :: (a -> B.Builder) -> UnitBody a -> B.Builder
encodeBody ann = \case
  UnitTypes decls -> B.char7 'T' <> encList typeDecl decls
  UnitEffect decl -> B.char7 'E' <> effectDecl decl
  UnitClass decl ->
    B.char7 'K'
      <> tyName (cdName decl)
      <> encTyVar (cdParam decl)
      <> encList tyName (cdSupers decl)
      <> encList (\m -> encIdent (msName m) <> encTy (msType m)) (cdMethods decl)
  UnitValue name said bound -> B.char7 'V' <> encIdent name <> encOptional encTy said <> encodeExpr ann bound
  UnitGroup group -> B.char7 'G' <> encList (encBinding ann) group
  where
    typeDecl decl =
      tyName (tdName decl)
        <> encList encTyVar (tdParams decl)
        <> encTy (tdType decl)
        <> encList (\(f, e) -> encLabel f <> encodeExpr (const mempty) (renameExpr (numbered (exprIds e)) e)) (tdDefaults decl)
    effectDecl decl =
      encEffect (edName decl)
        <> encList encTyVar (edParams decl)
        <> encList (\op -> encOperation (opName op) <> encTy (opParam op) <> encTy (opResult op)) (edOps decl)
    tyName (TyName n) = encText n

encodeRef :: Ref -> B.Builder
encodeRef = \case
  RefValue n -> B.char7 'v' <> encIdent n
  RefType (TyName n) -> B.char7 't' <> encText n
  RefEffect e -> B.char7 'e' <> encEffect e

encodeExpr :: (a -> B.Builder) -> Expr a -> B.Builder
encodeExpr ann (Expr at body) =
  ann at <> case body of
    Var n -> B.char7 'v' <> encIdent n
    Lit l -> B.char7 'l' <> encText (T.pack (show l))
    Lambda params inner -> B.char7 'f' <> encList (\(param, said) -> encIdent param <> encOptional encTy said) params <> go inner
    App fn args -> B.char7 'a' <> go fn <> encList go args
    Record fields -> B.char7 'r' <> encList (\(l, e) -> encLabel l <> go e) fields
    Spread base fields -> B.char7 's' <> go base <> encList (\(l, e) -> encLabel l <> go e) fields
    Field e l -> B.char7 'd' <> go e <> encLabel l
    Variant l e -> B.char7 'c' <> encLabel l <> go e
    Match e arms ->
      B.char7 'm' <> go e <> encList (\arm -> encLabel (armCase arm) <> encIdent (armBind arm) <> go (armBody arm)) arms
    Let n said bound rest -> B.char7 'L' <> encIdent n <> encOptional encTy said <> go bound <> go rest
    LetRec group rest -> B.char7 'R' <> encList (encBinding ann) group <> go rest
    Prim op es -> B.char7 'p' <> encText (T.pack (show op)) <> encList go es
    If c t e -> B.char7 'i' <> go c <> go t <> go e
    Perform eff op e -> B.char7 'P' <> encEffect eff <> encOperation op <> go e
    Handle e handler ->
      B.char7 'H'
        <> go e
        <> encEffect (hEffect handler)
        <> encOptional (\(n, held) -> encIdent n <> go held) (hState handler)
        <> encOptional (\(n, returned) -> encIdent n <> go returned) (hReturn handler)
        <> encList
          ( \c ->
              encOperation (cOperation c) <> encIdent (cParam c) <> encIdent (cContinuation c) <> go (cBody c)
          )
          (hClauses handler)
  where
    go = encodeExpr ann

encBinding :: (a -> B.Builder) -> RecBinding (Expr a) -> B.Builder
encBinding ann b =
  encIdent (rbName b) <> encOptional encTy (rbSignature b) <> encList encIdent (rbParams b) <> encodeExpr ann (rbBody b)

encTy :: Ty -> B.Builder
encTy = \case
  TInt -> B.char7 'I'
  TBool -> B.char7 'B'
  TString -> B.char7 'S'
  TChar -> B.char7 'C'
  TFloat -> B.char7 'F'
  TInt64 -> B.char7 'W'
  TUnit -> B.char7 'U'
  TRecord fields -> B.char7 'r' <> encList (\(l, t) -> encLabel l <> encTy t) fields
  TVariant cases -> B.char7 'v' <> encList (\(l, t) -> encLabel l <> encTy t) cases
  TNamed (TyName n) args -> B.char7 'n' <> encText n <> encList encTy args
  TVar v -> B.char7 'a' <> encTyVar v
  TApply v args -> B.char7 'p' <> encTyVar v <> encList encTy args
  TFun from to -> B.char7 'f' <> encList encTy from <> encTy to
  TArray inner -> B.char7 'l' <> encTy inner
  TConstrained inner constraints ->
    B.char7 'w' <> encTy inner <> encList (\(TyName c, v) -> encText c <> encTyVar v) constraints

encList :: (x -> B.Builder) -> [x] -> B.Builder
encList one xs = B.intDec (length xs) <> B.char7 ':' <> foldMap one xs

encOptional :: (x -> B.Builder) -> Maybe x -> B.Builder
encOptional one = maybe (B.char7 '-') ((B.char7 '+' <>) . one)

encText :: T.Text -> B.Builder
encText s = B.intDec (T.length s) <> B.char7 ':' <> B.byteString (TE.encodeUtf8 s)

encIdent :: Identifier -> B.Builder
encIdent (Identifier n) = encText n

encLabel :: Label -> B.Builder
encLabel (Label n) = encText n

encEffect :: Effect -> B.Builder
encEffect (Effect n) = encText n

encOperation :: Operation -> B.Builder
encOperation (Operation n) = encText n

encTyVar :: TyVar -> B.Builder
encTyVar (TyVar n) = encText n
