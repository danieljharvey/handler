-- | The WIT world, generated from the effects the program does not handle.
--
-- Phase 2 works out that set as the effect row of the entry point, and phase
-- 1 holds the signature of every operation. They meet here. One effect
-- becomes one interface, and one operation becomes one function in it.
--
-- A number, a bool, a string, unit, and a record, a list or a declared
-- variant of those cross the boundary. The canonical ABI does not carry GC
-- references across, so a function cannot. An effect whose signature needs
-- one cannot be an import, and 'witWorld' says so.
module Compiler.Wasm.Wit
  ( witWorld,
    WitError (..),
    renderWitError,
    witAnswer,
    recordName,
    witImports,
    witInterfaces,
    caseName,
    escaped,
    packageName,
    worldName,
    interfaceName,
    fileQualified,
    functionName,
  )
where

import Compiler.Typecheck (toSurface)
import Compiler.Typecheck.Types (Type)
import Compiler.Types
import Compiler.Wasm.Abi (boundaryTy, crosses, isTuple, nameVariants, nodeOf, pooled, witCases, withNodes)
import Data.Char (isAsciiLower, isAsciiUpper, isDigit, toLower)
import Data.List (intercalate)
import Data.Maybe (listToMaybe)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import System.FilePath (dropExtension, splitDirectories)

packageName :: String
packageName = "handler:program"

worldName :: String
worldName = "program"

-- | An operation the boundary cannot carry.
--
-- The typechecker already rejects a polymorphic effect at the entry point,
-- so what is left is a payload bigger than a number, such as a function.
data WitError
  = PayloadTooBig Span Effect Operation
  | -- | The program answers with something the boundary cannot carry, such
    -- as a function or a record.
    AnswerCannotCross Span
  | -- | An operation with the WIT name of a type its interface declares.
    -- WIT keeps an interface's types and functions in one namespace.
    OperationNameClash Span Effect Operation String
  | -- | An effect with the WIT name of a type the world declares for the
    -- answer. A world keeps its types and imports in one namespace too.
    EffectNameClash Span Effect String
  deriving (Eq, Ord, Show)

renderWitError :: (Span -> String) -> WitError -> String
renderWitError position = \case
  PayloadTooBig ann (Effect effect) (Operation operation) ->
    position ann
      <> ": "
      <> T.unpack operation
      <> " of "
      <> T.unpack effect
      <> " cannot be an import, because what it takes or gives cannot cross"
      <> " the boundary: a function cannot, and nor can a variant no type"
      <> " declares, or a type that makes a new type each time it mentions itself"
  OperationNameClash ann (Effect effect) (Operation operation) name ->
    position ann
      <> ": "
      <> T.unpack operation
      <> " of "
      <> T.unpack effect
      <> " and the type "
      <> name
      <> " are both "
      <> name
      <> " in WIT, which keeps the types and the functions of an interface in"
      <> " one namespace. Rename one of them"
  EffectNameClash ann (Effect effect) name ->
    position ann
      <> ": the effect "
      <> T.unpack effect
      <> " and the type "
      <> name
      <> " are both "
      <> name
      <> " in WIT, which keeps the types and the imports of a world in one"
      <> " namespace. Rename one of them"
  AnswerCannotCross ann ->
    position ann
      <> ": the program answers with something the boundary cannot carry."
      <> " A function cannot leave a component, and nor can a variant no type"
      <> " declares, or a type that makes a new type each time it mentions itself"

-- | What the exported @run@ answers with, as a WIT type.
--
-- 'Nothing' is unit, which is no result at all. A function cannot leave at
-- all, and saying so beats handing back a number that means nothing.
witAnswer :: Naming -> Span -> Type -> Either WitError (Maybe String)
witAnswer types ann answerType = case nameByShape types <$> toSurface answerType of
  Just TUnit -> Right Nothing
  Just ty | crosses (tableOf types) ty -> Right (Just (witType types (boundaryTy (tableOf types) ty)))
  _ -> Left (AnswerCannotCross ann)

-- | The program's types, with a node type for each one that mentions
-- itself. See 'withNodes'.
tableOf :: Naming -> TypeTable
tableOf = withNodes . typeTable . namingTypes

-- | A type, as WIT writes it. A record is named, so it is named by where it
-- comes in 'recordsIn'.
witType :: Naming -> Ty -> String
witType types = \case
  TInt -> "s32"
  -- The ABI carries a bool as a number, but WIT has a name for it.
  TBool -> "bool"
  TString -> "string"
  TChar -> "char"
  TFloat -> "f64"
  TInt64 -> "s64"
  TUnit -> "unit"
  -- What crosses for a value that holds a type that mentions itself.
  TRecord fields | isTuple fields -> "tuple<" <> intercalate ", " (map (witType types . snd) fields) <> ">"
  TRecord fields -> escaped (recordName types fields)
  -- An index into a pool, under the name of what it points at.
  TNamed name args | pooled (tableOf types) name -> escaped (indexName types name args)
  -- The whole point of an alias: the world says what the program said.
  TNamed name [] -> escaped (typeName types name)
  -- option is WIT's own option.
  TNamed name [held]
    | name == tdName optionType -> "option<" <> witType types held <> ">"
  -- WIT has no user-declared generics, so a name with arguments has no WIT
  -- name of its own. A variant gets one made from its name and its
  -- arguments. Anything else is an alias, so what it stands for goes in
  -- instead.
  ty@(TNamed name args)
    | Just _ <- witCases (tableOf types) ty -> escaped (variantName types name args)
    | otherwise -> maybe "unit" (witType types) (expand (tableOf types) name args)
  TVariant _ -> "unit"
  TArray held -> "list<" <> witType types held <> ">"
  TVar (TyVar name) -> T.unpack name
  TApply {} -> "unit"
  TFun {} -> "unit"
  TConstrained inner _ -> witType types inner

-- | What WIT calls an index into the pool of a type that mentions itself:
-- the type's own name, as a variant with arguments is named.
indexName :: Naming -> TyName -> [Ty] -> String
indexName types name args
  | null args = typeName types name
  | otherwise = variantName types name args

-- | WIT names a record; we do not.
--
-- A @type@ declaration gives one a real name, and that is the point of
-- writing one. Without it the name is made from the labels, which is stable
-- for one program and means nothing outside it.
recordName :: Naming -> [(Label, Ty)] -> String
recordName types fields =
  case [ name
       | TypeDecl {tdName = TyName name, tdParams = [], tdType = TRecord same} <- namingTypes types,
         same == fields
       ] of
    (name : _) -> typeName types (TyName name)
    [] -> intercalate "-" ("rec" : [kebab name | (Label name, _) <- fields])

-- | What WIT calls a variant with arguments: its name, then theirs. WIT has
-- no generics, so @either<int, string>@ is @either-s32-string@.
variantName :: Naming -> TyName -> [Ty] -> String
variantName types name args =
  intercalate "-" (typeName types name : map (map tidy . filter (/= '%') . witType types) args)
  where
    tidy c = if isAsciiLower c || isDigit c then c else '-'

-- | A case as WIT writes it: kebab-case, so @KeyDown@ is @key-down@. A case
-- that would be a WIT keyword, such as @List@, is written @%list@.
caseName :: Label -> String
caseName (Label name) = escaped (dropWhile (== '-') (concatMap word (T.unpack (baseName name))))
  where
    word c
      | isAsciiUpper c = ['-', toLower c]
      | c == '_' = "-"
      | otherwise = [c]

-- | A name with a @%@ in front when WIT would read it as a keyword.
--
-- Only WIT's text is written this way. The name itself has no @%@, so the
-- name a core module imports or exports is left as it is.
escaped :: String -> String
escaped name
  | name `elem` witKeywords = '%' : name
  | otherwise = name

witKeywords :: [String]
witKeywords =
  [ "as",
    "bool",
    "borrow",
    "char",
    "constructor",
    "enum",
    "export",
    "f32",
    "f64",
    "flags",
    "from",
    "func",
    "future",
    "import",
    "include",
    "interface",
    "list",
    "map",
    "option",
    "own",
    "package",
    "record",
    "resource",
    "result",
    "s16",
    "s32",
    "s64",
    "s8",
    "static",
    "stream",
    "string",
    "tuple",
    "type",
    "u16",
    "u32",
    "u64",
    "u8",
    "use",
    "variant",
    "with",
    "world"
  ]

-- | One thing a world has to declare before it can be mentioned.
data Declared
  = -- | @record point { x: s32, y: s32 }@
    DeclaredRecord String [(Label, Ty)]
  | -- | @type inches = s32;@
    DeclaredAlias String Ty
  | -- | @variant shape { box(rec-height-width), dot(s32), gone }@, or an
    -- @enum@ when no case carries anything.
    DeclaredVariant String [(Label, Ty)]

declaredName :: Declared -> String
declaredName (DeclaredRecord name _) = name
declaredName (DeclaredAlias name _) = name
declaredName (DeclaredVariant name _) = name

-- | Everything reachable from these types that needs its own line, innermost
-- first, without repeats. A type has to be declared before whatever mentions
-- it.
declarationsIn :: Naming -> [Ty] -> [Declared]
declarationsIn types = foldl add []
  where
    add seen ty = case ty of
      -- An index is a number, and its alias says what it points at. The
      -- node it points at is declared where its pool is, so nothing here
      -- walks into it.
      TNamed name args
        | pooled (tableOf types) name ->
            keep seen (DeclaredAlias (indexName types name args) TInt)
      -- A tuple has no name, so only what it holds is declared.
      TRecord fields | isTuple fields -> foldl add seen (map snd fields)
      -- option is WIT's own, so only what it holds is declared.
      TNamed name [held] | name == tdName optionType -> add seen held
      -- A declared variant is declared under its name, after what its
      -- cases carry.
      TNamed name args
        | Just cases <- witCases (tableOf types) ty ->
            let deeper = foldl add seen (map snd cases)
             in keep deeper (DeclaredVariant (variantName types name args) cases)
      -- A named record is declared under its name, and only under its name.
      -- Walking into it as though nobody had named it would declare it
      -- twice.
      -- A name is a reference now, so what it stands for is looked up.
      -- A name with arguments has no WIT name, so what it stands for is
      -- declared in its place.
      TNamed name args
        | not (null args) ->
            maybe seen (add seen) (expand (tableOf types) name args)
      TNamed name args -> case expand (tableOf types) name args of
        Just (TRecord fields) ->
          let deeper = foldl add seen (map snd fields)
           in keep deeper (DeclaredRecord (typeName types name) fields)
        Just inner ->
          let deeper = add seen inner
           in keep deeper (DeclaredAlias (typeName types name) inner)
        Nothing -> seen
      -- A record nobody named still has to be declared, under a name made
      -- from its labels.
      TRecord fields ->
        let deeper = foldl add seen (map snd fields)
         in keep deeper (DeclaredRecord (recordName types fields) fields)
      TArray held -> add seen held
      _ -> seen
    keep seen one
      | declaredName one `elem` map declaredName seen = seen
      | otherwise = seen <> [one]

renderDeclared :: Naming -> Declared -> String
renderDeclared types = \case
  DeclaredRecord name fields ->
    "record "
      <> escaped name
      <> " { "
      -- A field is a WIT name like any other, so an underscore in it is a
      -- hyphen. Left as it was, the world would not parse.
      <> intercalate ", " [escaped (kebab field) <> ": " <> witType types ty | (Label field, ty) <- fields]
      <> " }"
  DeclaredAlias name ty -> "type " <> escaped name <> " = " <> witType types ty <> ";"
  DeclaredVariant name cases
    | all ((== TUnit) . snd) cases ->
        "enum " <> escaped name <> " { " <> intercalate ", " (map (caseName . fst) cases) <> " }"
    | otherwise ->
        "variant "
          <> escaped name
          <> " { "
          <> intercalate ", " (map one cases)
          <> " }"
    where
      one (label, TUnit) = caseName label
      one (label, payload) = caseName label <> "(" <> witType types payload <> ")"

-- | Give a record the name of an alias that stands for it.
--
-- The entry point's type comes back from inference with no name on it, so a
-- record has to be matched by shape. Two aliases for the same record are
-- interchangeable, so either name describes it.
--
-- Only records. A scalar is already fully described by @s32@, and guessing
-- between @inches@ and @feet@ would put something in the world that is not
-- true.
nameByShape :: Naming -> Ty -> Ty
nameByShape types ty = case ty of
  -- A variant is named by its cases, which belong to one declaration.
  TVariant _ -> nameVariants table ty
  TRecord fields ->
    -- Only an alias with no parameters can name a shape. A parameterised
    -- one stands for a different shape for every argument.
    case [ name
         | TypeDecl {tdName = name, tdParams = [], tdType = shape} <- namingTypes types,
           sameShape table shape ty
         ] of
      (found : _) -> TNamed found []
      [] -> TRecord [(field, nameByShape types field') | (field, field') <- fields]
  TArray held -> TArray (nameByShape types held)
  other -> other
  where
    table = tableOf types

-- | Two types with every name looked up. A name is not part of a shape.
--
-- A name already seen stands for itself, which is what stops a type that
-- mentions itself from unfolding for ever.
sameShape :: TypeTable -> Ty -> Ty -> Bool
sameShape table left right = erase mempty left == erase mempty right
  where
    erase seen = \case
      TNamed name args
        | name `S.member` seen -> TNamed name (map (erase seen) args)
        | otherwise ->
            maybe
              (TNamed name args)
              (erase (S.insert name seen))
              (expand table name args)
      TRecord fields -> TRecord [(field, erase seen ty') | (field, ty') <- fields]
      TVariant cases -> TVariant [(c, erase seen ty') | (c, ty') <- cases]
      TArray held -> TArray (erase seen held)
      TFun from to -> TFun (map (erase seen) from) (erase seen to)
      other -> other

-- | The interfaces the world imports, with the operations of each.
--
-- A host has to implement exactly these, so a test that builds one needs the
-- same list the world was written from.
witImports :: [EffectDecl] -> [Import] -> [(String, [OpSig])]
witImports decls imports =
  [(interfaceName decl, edOps decl) | decl <- importedDecls decls imports]

-- | The world for one program.
--
-- @imports@ is the entry point's effect row, so an effect the program handles
-- itself never appears.
--
-- With an operation that returns to the host, the world exports @start@
-- and @resume@ in place of @run@, and that operation is no import: an
-- interface that held only it is not imported at all. See
-- 'Compiler.Wasm.Emit.yieldEntry'.
witWorld ::
  Span -> Type -> [TypeDecl] -> [EffectDecl] -> [Import] -> Maybe Text -> Either WitError String
witWorld ann answerType declared' decls imports yielding = do
  interfaces <- witInterfacesOf types imported
  answer <- case yieldSig of
    Nothing -> witAnswer types ann answerType
    Just _ -> Right Nothing
  exported <- case yieldSig of
    Nothing -> Right ["  export run: func()" <> maybe "" (" -> " <>) answer <> ";"]
    Just (effect, sig) -> do
      out <- boundary effect sig (opParam sig)
      back <- boundary effect sig (opResult sig)
      pure
        [ "  export start: func()" <> maybe "" (" -> " <>) out <> ";",
          "  export resume: func(" <> maybe "" ("answer: " <>) back <> ")" <> maybe "" (" -> " <>) out <> ";"
        ]
  let answerShape = boundaryTy (tableOf types) . nameByShape types <$> toSurface answerType
      shapes = case yieldSig of
        Nothing -> maybe [] pure answerShape
        Just (_, sig) -> map (boundaryTy (tableOf types)) [opParam sig, opResult sig]
      declared = declarationsIn types shapes
      answerDeclarations = map (renderDeclared types) declared
  case [ (decl, name)
       | decl <- imported,
         name <- map declaredName declared,
         name == interfaceName decl
       ] of
    ((decl, name) : _) -> Left (EffectNameClash (edSpan decl) (edName decl) name)
    [] -> Right ()
  pure $
    interfaces
      <> unlines
        ( ["world " <> worldName <> " {"]
            <> map ("  " <>) answerDeclarations
            <> ["  import " <> escaped (interfaceName decl) <> ";" | decl <- imported]
            <> exported
            <> ["}"]
        )
  where
    everything = importedDecls decls imports
    isYielded sig = let Operation op = opName sig in Just (baseName op) == yielding
    yieldSig = listToMaybe [(edName decl, sig) | decl <- everything, sig <- edOps decl, isYielded sig]
    imported =
      [ kept
      | decl <- everything,
        let kept = decl {edOps = filter (not . isYielded) (edOps decl)},
        not (null (edOps kept))
      ]
    types = namingFor declared' everything
    boundary effect sig ty
      | TUnit <- ty = Right Nothing
      | crosses (tableOf types) ty = Right (Just (witType types (boundaryTy (tableOf types) ty)))
      | otherwise = Left (PayloadTooBig (opSpan sig) effect (opName sig))

-- | The package and its interfaces, with no world.
--
-- A host that implements the interfaces needs exactly this, so there is one
-- of it and the two cannot drift apart.
witInterfaces :: [TypeDecl] -> [EffectDecl] -> [Import] -> Either WitError String
witInterfaces declared decls imports = witInterfacesOf (namingFor declared imported) imported
  where
    imported = importedDecls decls imports

-- | The package and these interfaces.
witInterfacesOf :: Naming -> [EffectDecl] -> Either WitError String
witInterfacesOf types imported = do
  interfaces <- traverse (renderInterface types) imported
  pure (unlines (["package " <> packageName <> ";", ""] <> concat interfaces))

-- | The types of a program, and the names its interfaces and their
-- functions take in WIT, which no type may take as well.
data Naming = Naming
  { namingTypes :: [TypeDecl],
    namingTaken :: S.Set String
  }

namingFor :: [TypeDecl] -> [EffectDecl] -> Naming
namingFor types imported =
  Naming
    types
    ( S.fromList
        ( map interfaceName imported
            <> [functionName (opName sig) | decl <- imported, sig <- edOps decl]
        )
    )

renderInterface :: Naming -> EffectDecl -> Either WitError [String]
renderInterface types decl = do
  case [ (sig, name)
       | sig <- edOps decl,
         name <- map declaredName declared,
         name == functionName (opName sig)
       ] of
    ((sig, name) : _) -> Left (OperationNameClash (opSpan sig) (edName decl) (opName sig) name)
    [] -> Right ()
  functions <- traverse (renderFunction types (edName decl)) (edOps decl)
  pure $
    ["interface " <> escaped (interfaceName decl) <> " {"]
      <> map (("  " <>) . renderDeclared types) declared
      <> map ("  " <>) functions
      <> ["}", ""]
  where
    declared = declarationsIn types (map (boundaryTy (tableOf types)) (signatureTypes decl))
    signatureTypes d = concat [[opParam sig, opResult sig] | sig <- edOps d]

renderFunction :: Naming -> Effect -> OpSig -> Either WitError String
renderFunction types effect sig = do
  parameter <- boundary (opParam sig)
  result <- boundary (opResult sig)
  pure $
    escaped (functionName (opName sig))
      <> ": func("
      <> intercalate ", " ["v: " <> shown | Just shown <- [parameter]]
      <> ")"
      <> maybe "" (" -> " <>) result
      <> ";"
  where
    boundary ty
      | TUnit <- ty = Right Nothing
      | crosses (tableOf types) ty = Right (Just (witType types (boundaryTy (tableOf types) ty)))
      | otherwise = Left (PayloadTooBig (opSpan sig) effect (opName sig))

-- | WIT names are kebab-case, so an underscore becomes a hyphen.
--
-- An effect another file declares is named by that file as well:
-- @writer@ from @./io.hnd@ is @io-writer@, and from @./lib/io.hnd@ it is
-- @lib-io-writer@. So two files can each declare a @log@ and both reach the
-- host. The file a build starts from names its own effects alone.
interfaceName :: EffectDecl -> String
interfaceName decl = fileQualified (edFile decl) (kebab effect)
  where
    Effect effect = edName decl

-- | What WIT calls a declared type: the name its file gave it, or that name
-- after its file's when another type of the program has the same one. Two
-- files may each have a @point@, and one world cannot declare two.
--
-- WIT keeps the types and the functions of an interface in one namespace,
-- and the types and the imports of a world in another. So a type with the
-- name of an operation or an effect gets @-type@ after it. The host finds
-- an operation by its name, so the operation keeps its own.
typeName :: Naming -> TyName -> String
typeName types name@(TyName named)
  -- A node type is named after the type it is the node of.
  | Just of' <- nodeOf name = typeName types of' <> "-node"
  | plain `S.member` namingTaken types = plain <> "-type"
  | otherwise = plain
  where
    plain
      | any clashes (namingTypes types) = fileQualified (tdFile =<< own) (kebabType named)
      | otherwise = kebabType named
    clashes d = tdName d /= name && baseOf (tdName d) == baseName named
    own = case [d | d <- namingTypes types, tdName d == name] of
      (d : _) -> Just d
      [] -> Nothing
    baseOf (TyName n) = baseName n

-- | A name after the words of the file it comes from, when it comes from
-- one other than the file a build starts from.
fileQualified :: Maybe FilePath -> String -> String
fileQualified file name = case file of
  Nothing -> name
  Just path -> intercalate "-" (concatMap fileWords (splitDirectories (dropExtension path)) <> [name])
  where
    -- A word of a WIT name is lower case letters and digits, and starts with
    -- a letter, and a hyphen goes only between two words. So each part of
    -- the path gives the words between the characters a word cannot hold:
    -- @my_lib@ gives @my@ and @lib@, and a root such as @/@ gives none. A
    -- path the build could not make relative to its entry is absolute, and
    -- @/Users/me/io@ is @users-me-io@.
    fileWords ".." = ["up"]
    fileWords part = map start (words (map tidyChar part))
    start word@(first : _) | isAsciiLower first = word
    start word = 'f' : word
    tidyChar c
      | isAsciiLower c || isDigit c = c
      | isAsciiUpper c = toLower c
      | otherwise = ' '

functionName :: Operation -> String
functionName (Operation operation) = kebab operation

-- | A name as WIT writes it. A name linking made, @log#ab12cd34@, crosses
-- under the name its file gave it.
-- | A type's name as WIT writes it: lower case with hyphens, so
-- @HoldRing@ is @hold-ring@, the way a case's name is written.
kebabType :: Text -> String
kebabType name = dropWhile (== '-') (concatMap word (T.unpack (baseName name)))
  where
    word c
      | isAsciiUpper c = ['-', toLower c]
      | c == '_' = "-"
      | otherwise = [c]

kebab :: Text -> String
kebab = T.unpack . T.map (\c -> if c == '_' then '-' else c) . baseName
