{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The syntax tree, its annotations, and the declarations around it.
--
-- Nothing here knows about evaluation. "Compiler" holds the machine, and the
-- parser depends on this module alone.
module Compiler.Types
  ( Span (..),
    mergeSpan,
    renderPosition,
    renderPositionIn,
    sourceFiles,
    locateSpan,
    joinSources,
    Expr (..),
    ExprF (..),
    Handler (..),
    Clause (..),
    Arm (..),
    RecBinding (..),
    EffectDecl (..),
    OpSig (..),
    TypeDecl (..),
    TypeDocs (..),
    MemberComments (..),
    noDocs,
    docLines,
    memberDoc,
    ClassDecl (..),
    MethodSig (..),
    InstanceDecl (..),
    instanceBinding,
    instanceDictionary,
    instanceHead,
    ownConstraints,
    preludeOffset,
    inPrelude,
    superLabel,
    superName,
    Program (..),
    ImportDecl (..),
    ImportItem (..),
    ImportKind (..),
    kindKeyword,
    TestDecl (..),
    TestKind (..),
    isBench,
    testEffect,
    optionType,
    orderingType,
    stepType,
    builtinTypes,
    eqClass,
    ordClass,
    ordInstances,
    builtinNullary,
    importedAs,
    baseName,
    wildcardCase,
    Ty (..),
    TyVar (..),
    TyName (..),
    TypeTable,
    typeTable,
    Layout (..),
    rowLayouts,
    rowSlots,
    hiddenRow,
    isHiddenRow,
    withHiddenRows,
    effectRows,
    constructors,
    expand,
    substituteTy,
    Import,
    importedOps,
    importedDecls,
    phantoms,
    realVars,
    Effect (..),
    Operation (..),
    Identifier (..),
    Label (..),
    sortFields,
    Lit (..),
    PrimOp (..),
    primOperandTypes,
    primResultType,
    isValuePrim,
    isValue,
    builtinFunctions,
    Compared (..),
    applyPrim,
    ValueAnswer (..),
    applyValuePrim,
    answerWith,
    printedForm,
    charLiteral,
    escapeChar,
    escapeString,
    isCharCode,
    showFloat,
    floatSource,
    readFloat,
    readInt64,
    isHostPrint,
    hostReads,
    isHostDiscard,
  )
where

import Data.Bits (shiftR, (.&.))
import Data.Char (isDigit, isPrint, ord)
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.Int (Int32, Int64)
import Data.List (sortOn)
import Data.Map qualified as M
import Data.Maybe (fromMaybe)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import GHC.Float (castDoubleToWord64)
import Numeric (showHex)

-------------------------------------------------------------------------------
-- annotations
-------------------------------------------------------------------------------

-- | A range of the input, as byte offsets.
--
-- @spanEnd@ is where the next token starts, so it includes any whitespace and
-- comments that follow the node. Use @spanStart@ to point at an error.
data Span = Span
  { spanStart :: Int,
    spanEnd :: Int
  }
  deriving (Eq, Ord, Show)

-- | The span from the start of the first to the end of the second.
mergeSpan :: Span -> Span -> Span
mergeSpan (Span start _) (Span _ end) = Span start end

-- | Point at the start of a span, as @input:\<line>:\<column>@.
--
-- Every error a user sees starts with this, so there is one of it.
renderPosition :: Text -> Span -> String
renderPosition = renderPositionIn "input"

-- | The same, in a file called something else.
--
-- A span in another file of the build is shown in that file. See
-- 'joinSources'.
renderPositionIn :: String -> Text -> Span -> String
renderPositionIn label whole span' =
  file <> ":" <> show line <> ":" <> show column
  where
    (file, source, Span start _) = locateSpan label whole span'
    prefix = T.take start source
    line = T.count "\n" prefix + 1
    column = T.length (T.takeWhileEnd (/= '\n') prefix) + 1

-- | The text messages are rendered against: the file a build starts from,
-- then every other file of the build, each after a marker line that names
-- it and says where its spans start.
--
-- The code of a library has its spans moved on by a number that belongs to
-- its file, the same in every build. So a message about it, made anywhere,
-- points into the right file, nothing that renders a message needs to know
-- there are several, and a cache keyed by spans finds a library's units in
-- every build that imports it.
joinSources :: Text -> [(FilePath, Int, Text)] -> Text
joinSources entry others =
  entry
    <> T.concat
      [ T.singleton marker <> T.pack path <> "\t" <> T.pack (show base) <> "\n" <> text
      | (path, base, text) <- others
      ]

-- | What starts the marker line of each file after the first. No source
-- file holds it.
marker :: Char
marker = '\0'

-- | The files of a joined text: each one's name, where its spans start, and
-- its text. The first is the one a build starts from, and has the name it
-- is given.
sourceFiles :: String -> Text -> [(String, Int, Text)]
sourceFiles label whole = case T.splitOn (T.singleton marker) whole of
  [] -> [(label, 0, whole)]
  (entry : others) -> (label, 0, entry) : map file others
  where
    file chunk =
      let (header, after) = T.breakOn "\n" chunk
          (path, base) = T.breakOn "\t" header
       in (T.unpack path, read (T.unpack (T.drop 1 base)), T.drop 1 after)

-- | Which file of a joined text a span is in, that file's text, and the span
-- within it. It is the file whose spans start nearest below it.
locateSpan :: String -> Text -> Span -> (String, Text, Span)
locateSpan label whole span'@(Span start end) =
  case [file | file@(_, base, _) <- sourceFiles label whole, base <= start] of
    [] -> (label, whole, span')
    found ->
      let (name, base, text) = foldr1 (\a@(_, x, _) b@(_, y, _) -> if x >= y then a else b) found
       in (name, text, Span (start - base) (end - base))

-------------------------------------------------------------------------------
-- syntax
-------------------------------------------------------------------------------

-- | One layer of the syntax tree. The recursion is in the parameter, so
-- Functor, Foldable and Traversable give you the generic walks.
data ExprF e
  = Var Identifier
  | Lit Lit
  | -- | @\\x y -> body@: a function of every parameter it names, each with
    -- the type written for it, if any. It takes them all at once. There is
    -- no currying: @\\x -> \\y -> body@ is a function of one parameter
    -- that answers another.
    Lambda [(Identifier, Maybe Ty)] e
  | -- | @f a b@: a call with every argument the function takes.
    App e [e]
  | -- | @{ x = 1, y = 2 }@. The fields stay in the order they were written,
    -- so their effects run left to right.
    Record [(Label, e)]
  | -- | @{ ...g, food: f }@: the record @g@, with the fields written in place
    -- of its own. The base runs first, then the fields, left to right as
    -- written. Every field written has to be one the base has, so a misspelt
    -- field is an error and not a new field. A written field may change the
    -- type of what it replaces.
    --
    -- Nothing after the typechecker sees one. It becomes the base bound to a
    -- name, each field bound in turn, and the whole record built again.
    Spread e [(Label, e)]
  | -- | @r.x@
    Field e Label
  | -- | @Ok 1@. Which variant it belongs to is looked up from the name, the
    -- way @perform@ looks up its effect.
    Variant Label e
  | -- | @match e with { Ok x -> ...; Err s -> ... }@. Every case of the
    -- variant has an arm, and no others.
    Match e [Arm e]
  | -- | @let x : int = 1; body@. The type is what the source wrote, and
    -- 'Nothing' is a binding that wrote none. It says what the bound name
    -- has, whichever way the binding was written, so @let f x : int -> int@
    -- and @let f : int -> int = \\x -> ..@ say the same thing.
    --
    -- A signature carries no effect row, the way an operation's does not, so
    -- it says what a value is and not what reaching it performs.
    Let Identifier (Maybe Ty) e e
  | -- | @let rec f x = e and g y = e2; body@. Every name of the group is in
    -- scope in every body, which is what @and@ buys.
    --
    -- A recursive binding is always a function. There is no syntax for a
    -- recursive value, because the machine cannot build one without a
    -- mutable environment.
    LetRec [RecBinding e] e
  | -- | An operator and its operands. 'primOperandTypes' says how many
    -- there are and what each one takes.
    Prim PrimOp [e]
  | -- | The condition is a bool, and the two branches share one type.
    If e e e
  | -- | The effect label is resolved from the declarations, so the machine
    -- never needs a signature environment. The parser fills it in.
    Perform Effect Operation e
  | Handle e (Handler e)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | A tree with one annotation on every node. @Expr Span@ comes out of the
-- parser. @Expr ()@ is the same tree with the annotations thrown away.
data Expr a = Expr
  { exprAnn :: a,
    exprBody :: ExprF (Expr a)
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One handler serves a whole effect. It supplies a clause for every
-- operation the effect declares, and an optional return clause.
--
-- A handler may hold a value: @handle e with state(s = 0) { .. }@. The
-- expression is its first value, worked out before the body runs and
-- outside the handler. The name is in scope in every clause and in the
-- return clause, as the value the handler holds now. A clause of such a
-- handler resumes with the next one as well: @k v s@.
data Handler e = Handler
  { hEffect :: Effect,
    hState :: Maybe (Identifier, e),
    hReturn :: Maybe (Identifier, e),
    hClauses :: [Clause e]
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One binding of a @let rec@ group.
--
-- Every binding of a group takes a parameter, so each one is a function and
-- nothing has to tie a knot through a mutable environment. A group of one is
-- an ordinary recursive binding.
data RecBinding e = RecBinding
  { rbName :: Identifier,
    rbSignature :: Maybe Ty,
    -- | Every parameter, in order. There is at least one.
    rbParams :: [Identifier],
    rbBody :: e
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One arm of a @match@. The payload is bound to @armBind@.
data Arm e = Arm
  { armCase :: Label,
    armBind :: Identifier,
    armBody :: e
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One operation of a handler. @cContinuation@ is bound to the captured
-- continuation, so the clause body decides whether and how often to resume.
data Clause e = Clause
  { cOperation :: Operation,
    cParam :: Identifier,
    cContinuation :: Identifier,
    cBody :: e
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | An effect is a named group of operations, the way a typeclass is a named
-- group of methods. Rows will track the group, not the operation.
-- | Declarations carry their own span, because a name clash between two of
-- them has no expression to point at.
data EffectDecl = EffectDecl
  { edSpan :: Span,
    edName :: Effect,
    -- | The parameters, in the order they were written. These become the
    -- arguments the effect row carries beside the label, so two @perform@ of
    -- one effect in one row have to agree on them.
    --
    -- A variable in a signature that is not one of these is fresh at every
    -- use instead, which is what @fail : unit -> a@ needs.
    edParams :: [TyVar],
    edOps :: [OpSig],
    -- | The file that declares it, when that is not the file a build starts
    -- from, relative to that file's directory. A world names the effect by
    -- it, so two files can each have a @log@. It is not part of the effect:
    -- two files that declare the same effect declare one, under the name
    -- the first gave it.
    edFile :: Maybe FilePath
  }
  deriving (Eq, Ord, Show)

data OpSig = OpSig
  { opSpan :: Span,
    opName :: Operation,
    opParam :: Ty,
    opResult :: Ty
  }
  deriving (Eq, Ord, Show)

-- | @type point = { x : int, y : int }@, or @type list<a> = ..@ with
-- parameters.
--
-- An alias, not a new type. It stands for what it names everywhere, and the
-- typechecker never sees it. Its one job is to give a shape a name, which is
-- what WIT wants and what a reader wants.
data TypeDecl = TypeDecl
  { tdSpan :: Span,
    tdName :: TyName,
    -- | The parameters, in the order they were written. A parameter is in
    -- scope in the body and nowhere else, so it hides a declared type of
    -- the same name.
    tdParams :: [TyVar],
    tdType :: Ty,
    -- | What a record type's fields hold when a construction leaves them
    -- out: @look: String = ""@. Each is a value that names nothing but
    -- cases and its own parameters, so it means the same in every file and
    -- is copied to where the record is built.
    tdDefaults :: [(Label, Expr Span)],
    -- | The comments written with it: the doc above it, and the comments
    -- in its record's field list or its variant's case list. Not part of
    -- its hash, so a comment changes nothing that uses the type.
    tdDocs :: TypeDocs,
    -- | The file that declares it, when that is not the file a build starts
    -- from, the way 'edFile' is. A world names a type by it only when two
    -- types it carries have one name.
    tdFile :: Maybe FilePath
  }
  deriving (Eq, Ord, Show)

-- | The comments of a type declaration, which the lexer throws away, so
-- the parser finds them again in the source.
--
-- Its doc is the @--@ lines right above @type@, with no blank line between.
-- Each field of a record it declares, and each case of a variant, has the
-- comments in front of it, by the name the declaring file writes. Those
-- right above it are its doc; one between @type T =@ and @{ first@ is the
-- first field's.
data TypeDocs = TypeDocs
  { docsOwn :: [Text],
    docsMembers :: [(Text, MemberComments)],
    -- | Comments after the last field or case, before the bracket closes.
    docsClosing :: [Text],
    -- | How far from the start of the declaration its bracket closes, or 0
    -- when it declares no record or variant at its top. The comments before
    -- that are the declaration's, and the formatter prints them in it.
    docsLength :: Int
  }
  deriving (Eq, Ord, Show)

-- | The comments in front of one field or case, each as written, with an
-- empty one for a blank line, and the one at the end of its line.
data MemberComments = MemberComments
  { mcBefore :: [Text],
    mcAfter :: Maybe Text
  }
  deriving (Eq, Ord, Show)

noDocs :: TypeDocs
noDocs = TypeDocs [] [] [] 0

-- | The @--@ lines right in front of something, as text: the run after the
-- last blank line, if each of them is a line comment.
docLines :: [Text] -> [Text]
docLines before = reverse (map uncomment (takeWhile isLine (reverse before)))
  where
    isLine c = "--" `T.isPrefixOf` c
    uncomment c = let rest = T.drop 2 c in fromMaybe rest (T.stripPrefix " " rest)

-- | The doc of a field or a case, by the name the declaring file writes.
memberDoc :: TypeDocs -> Text -> [Text]
memberDoc docs name = maybe [] (docLines . mcBefore) (lookup name (docsMembers docs))

-- | The name of a type alias.
newtype TyName = TyName Text
  deriving newtype (Eq, Ord, Show)

-- | What every declared name stands for: its parameters and its body.
type TypeTable = M.Map TyName ([TyVar], Ty)

-- | The constructors a declaration gives, each with what it carries.
--
-- A variant gives its cases. A record gives one constructor with the
-- record's own name, which carries the record: @Coord { x: 1, y: 2 }@. So a
-- record type and a case share one namespace, as a data constructor does in
-- Haskell, and a record type with the name of a case is declared twice.
--
-- A type that is neither, an alias of a scalar or of another name, gives
-- none.
constructors :: TypeDecl -> [(Label, Ty)]
constructors decl = case tdType decl of
  TVariant cases -> cases
  TRecord _ -> [(Label (unName (tdName decl)), tdType decl)]
  _ -> []
  where
    unName (TyName n) = n

typeTable :: [TypeDecl] -> TypeTable
typeTable types = M.fromList [(tdName t, (tdParams t, tdType t)) | t <- withHiddenRows types]

-- | Where the effect rows of a declared type's arrows come from.
--
-- An arrow written in a declaration says nothing about its effects, and
-- each use of the type must agree on them, or a function put into the type
-- loses what it performs. So each arrow position is a parameter of the
-- type that nobody writes: a hidden row. A name inside the body takes that
-- name's hidden rows from the outer type's, so they are parameters too.
--
-- Types that mention each other are one group, which has one list of
-- hidden rows, and a name of the group inside the body passes the whole
-- list on. That keeps the list finite. Each member's own arrows start at
-- its offset in the list.
data Layout = Layout
  { lyGroup :: S.Set TyName,
    lyOffset :: Int,
    lyTotal :: Int
  }
  deriving (Eq, Show)

-- | The layout of every declared type. A type whose group holds no arrow
-- has a total of 0.
rowLayouts :: TypeTable -> M.Map TyName Layout
rowLayouts table = foldl group mempty components
  where
    components =
      map flattenSCC $
        stronglyConnComp
          [ (name, name, S.toList (S.filter (`M.member` table) (namesIn body)))
          | (name, (_, body)) <- M.toList table
          ]
    group done members =
      let set = S.fromList members
          own = [(m, rowSlots done set (snd (table M.! m))) | m <- members]
          offsets = scanl (+) 0 (map snd own)
          total = sum (map snd own)
       in foldl
            (\acc ((m, _), offset) -> M.insert m (Layout set offset total) acc)
            done
            (zip own offsets)

-- | How many hidden rows a type takes the place of in a body: one for each
-- arrow, and a name's own for each name outside the group.
rowSlots :: M.Map TyName Layout -> S.Set TyName -> Ty -> Int
rowSlots layouts group = go
  where
    go = \case
      TFun from to -> 1 + sum (map go from) + go to
      TNamed name args ->
        (if S.member name group then 0 else maybe 0 lyTotal (M.lookup name layouts))
          + sum (map go args)
      TApply _ args -> sum (map go args)
      TRecord fields -> sum (map (go . snd) fields)
      TVariant cases -> sum (map (go . snd) cases)
      TArray held -> go held
      TConstrained inner _ -> go inner
      _ -> 0

-- | The declared names a type mentions.
namesIn :: Ty -> S.Set TyName
namesIn = \case
  TNamed name args -> S.insert name (foldMap namesIn args)
  TFun from to -> foldMap namesIn from <> namesIn to
  TApply _ args -> foldMap namesIn args
  TRecord fields -> foldMap (namesIn . snd) fields
  TVariant cases -> foldMap (namesIn . snd) cases
  TArray held -> namesIn held
  TConstrained inner _ -> namesIn inner
  _ -> mempty

-- | The @n@th hidden row. No name a program writes starts with @%@.
hiddenRow :: Int -> TyVar
hiddenRow n = TyVar (T.pack ('%' : show n))

isHiddenRow :: TyVar -> Bool
isHiddenRow (TyVar name) = "%" `T.isPrefixOf` name

-- | Each declaration with its hidden rows after the parameters it writes.
withHiddenRows :: [TypeDecl] -> [TypeDecl]
withHiddenRows types =
  [ t {tdParams = tdParams t <> map hiddenRow [0 .. total - 1]}
  | t <- types,
    let total = maybe 0 lyTotal (M.lookup (tdName t) layouts)
  ]
  where
    layouts = rowLayouts (M.fromList [(tdName t, (tdParams t, tdType t)) | t <- types])

-- | How many hidden rows an effect takes: the arrows and names in its
-- operations' signatures, in the order they are written.
effectRows :: M.Map TyName Layout -> EffectDecl -> Int
effectRows layouts decl =
  sum [rowSlots layouts mempty (opParam sig) + rowSlots layouts mempty (opResult sig) | sig <- edOps decl]

-- | What a name stands for, with each argument put in for its parameter.
--
-- 'Nothing' is a name nothing declares. A parameter with no argument is
-- left as it was, which only happens when the arity check has already
-- failed and the program is going to be rejected anyway.
expand :: TypeTable -> TyName -> [Ty] -> Maybe Ty
expand table name args = do
  (params, body) <- M.lookup name table
  pure (substituteTy (M.fromList (zip params args)) body)

-- | An effect the program does not handle, with the arguments it is used
-- at. @error<string>@ is a label and one argument.
--
-- This is the entry point's effect row, which is exactly the import list.
type Import = (Effect, [Ty])

-- | The operations of an imported effect, with the effect's arguments put in
-- for its parameters.
--
-- The world and the host module both read this, so neither one has to know
-- that an effect takes parameters at all.
--
-- An operation's own type variables are left only where nothing holds
-- them ('realVars'), so they say nothing about what crosses, and 'Unit'
-- goes in for each.
importedOps :: [EffectDecl] -> Import -> [OpSig]
importedOps decls (label, args) =
  [ sig
      { opParam = unitVars (substituteTy (assign decl) (opParam sig)),
        opResult = unitVars (substituteTy (assign decl) (opResult sig))
      }
  | decl <- decls,
    edName decl == label,
    sig <- edOps decl
  ]
  where
    assign decl = M.fromList (zip (edParams decl) args)
    unitVars = \case
      TVar _ -> TUnit
      TRecord fields -> TRecord [(l, unitVars ty) | (l, ty) <- fields]
      TVariant cases -> TVariant [(l, unitVars ty) | (l, ty) <- cases]
      TNamed name more -> TNamed name (map unitVars more)
      TArray held -> TArray (unitVars held)
      TFun from to -> TFun (map unitVars from) (unitVars to)
      TConstrained ty constraints -> TConstrained (unitVars ty) constraints
      other -> other

-- | The parameters of each type that nothing in it holds, by position: in
-- @type Widget<k> = < Text: String, Box: Array<Widget<k>> >@, @k@. A
-- parameter passed on only to such a parameter, here of @Widget@ itself,
-- holds nothing either. So each type starts with all its parameters, and
-- loses each one its body holds, until nothing changes.
phantoms :: TypeTable -> M.Map TyName (S.Set Int)
phantoms table = settle (M.map (\(params, _) -> S.fromList [0 .. length params - 1]) table)
  where
    settle current =
      let next = M.mapWithKey (keep current) current
       in if next == current then current else settle next
    keep current name kept = case M.lookup name table of
      Just (params, body) ->
        let held = varsHeld current body
         in S.filter (\i -> (params !! i) `S.notMember` held) kept
      Nothing -> kept

-- | The variables a type holds: all but those passed only to parameters
-- that hold nothing ('phantoms').
realVars :: TypeTable -> Ty -> S.Set TyVar
realVars table = varsHeld (phantoms table)

varsHeld :: M.Map TyName (S.Set Int) -> Ty -> S.Set TyVar
varsHeld held = go
  where
    go = \case
      TVar var -> S.singleton var
      TApply var args -> S.insert var (foldMap go args)
      TNamed name args ->
        let empty = M.findWithDefault S.empty name held
         in mconcat [go arg | (i, arg) <- zip [0 ..] args, i `S.notMember` empty]
      TRecord fields -> foldMap (go . snd) fields
      TVariant cases -> foldMap (go . snd) cases
      TArray inner -> go inner
      TFun from to -> foldMap go from <> go to
      TConstrained ty constraints -> go ty <> S.fromList (map snd constraints)
      _ -> S.empty

-- | The declarations of the imported effects, with each one's arguments
-- already put in.
--
-- Everything below the typechecker reads these, so no part of the world or
-- the host module has to know that an effect takes parameters.
importedDecls :: [EffectDecl] -> [Import] -> [EffectDecl]
importedDecls decls imports =
  [ decl {edParams = [], edOps = importedOps decls one}
  | one@(label, _) <- imports,
    decl <- decls,
    edName decl == label
  ]

-- | Put a type in for every mention of a parameter.
substituteTy :: M.Map TyVar Ty -> Ty -> Ty
substituteTy assign = go
  where
    go = \case
      TVar name -> M.findWithDefault (TVar name) name assign
      -- What the variable stands for takes the arguments after its own, so
      -- @f<a>@ with @List@ for @f@ is @List<a>@.
      TApply name args -> case M.lookup name assign of
        Just (TNamed (TyName "Array") []) | [one] <- args -> TArray (go one)
        Just (TNamed held more) -> TNamed held (more <> map go args)
        Just (TApply held more) -> TApply held (more <> map go args)
        Just (TVar held) -> TApply held (map go args)
        _ -> TApply name (map go args)
      TRecord fields -> TRecord [(label, go ty) | (label, ty) <- fields]
      TVariant cases -> TVariant [(label, go ty) | (label, ty) <- cases]
      TNamed name args -> TNamed name (map go args)
      TArray held -> TArray (go held)
      TFun from to -> TFun (map go from) (go to)
      TConstrained ty constraints -> TConstrained (go ty) constraints
      other -> other

-- | Declarations, then one expression to run.
data Program a = Program
  { pImports :: [ImportDecl],
    pTypes :: [TypeDecl],
    pDecls :: [EffectDecl],
    -- | The classes, in the order they were written. A class is a
    -- declaration, the way a type is, so it is not in the block.
    pClasses :: [ClassDecl],
    -- | Which class, which type, and which binding is which method, for each
    -- instance. The methods themselves are bindings in the block, where the
    -- instance is written. See 'InstanceDecl'.
    pInstances :: [InstanceDecl],
    pBody :: Expr a,
    -- | Where each statement of the file's block written with @export@
    -- starts, after the word: a type, an effect, a class or a binding. A
    -- library gives the files that import it these and nothing else of its
    -- own. See "Compiler.Load".
    pExports :: [Int],
    -- | The tests the file's block holds, in order. They are not in the
    -- tree: a test runs nothing when the program runs, so nothing that
    -- compiles the program needs to step round one. Each sees the bindings
    -- above where it is written.
    pTests :: [TestDecl a],
    -- | Whether the block ends in an expression. A library file has none:
    -- its block is bindings and nothing else, and the parser puts a @()@
    -- at the end so the tree has the same shape as any other.
    pEntry :: Bool
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | @class Show a { show: a -> String }@.
--
-- A class lists its methods the way an effect lists its operations. Its
-- name is a type's name, and shares their namespace.
data ClassDecl = ClassDecl
  { cdSpan :: Span,
    cdName :: TyName,
    -- | The one parameter. A method's type says where it goes.
    cdParam :: TyVar,
    -- | Its superclasses, after @where@: @class Ord a where Eq a@. An
    -- instance of the class needs one of each for its type, and a binding
    -- that has the class has each of them too.
    cdSupers :: [TyName],
    cdMethods :: [MethodSig],
    -- | The file that declares it, when that is not the file a build starts
    -- from, the way 'tdFile' is.
    cdFile :: Maybe FilePath
  }
  deriving (Eq, Ord, Show)

-- | @show: a -> String@, one method of a class.
data MethodSig = MethodSig
  { msSpan :: Span,
    msName :: Identifier,
    msType :: Ty
  }
  deriving (Eq, Ord, Show)

-- | @instance Show Coord { show c = .. }@, as a list beside the block.
--
-- The methods are one @let rec@ group in the block, where the instance is
-- written, each bound to a name no source can write: 'instanceBinding'. So
-- an instance sees the bindings above it, and its methods may call each
-- other and themselves. This says which binding is which method, so the
-- typechecker can find one and the printer can write the instance back.
data InstanceDecl = InstanceDecl
  { inSpan :: Span,
    inClass :: TyName,
    -- | The type it is for, as written: a built-in type, or a declared one
    -- with a variable for each parameter.
    inType :: Ty,
    -- | What it needs, after @where@: @instance Show List<a> where Show a@.
    -- Each is a class and one of the type's variables.
    inContext :: [(TyName, TyVar)],
    -- | Each method, and the binding that holds it.
    inMethods :: [(Identifier, Identifier)],
    -- | The binding that holds every method at once, as a record by the
    -- methods' names: what a binding with a constraint is given for it.
    inDictionary :: Identifier
  }
  deriving (Eq, Ord, Show)

-- | The binding that holds a method of an instance: @show\@Coord@. An @\@@
-- is not in any name a source can write, so it never meets one.
instanceBinding :: Identifier -> Ty -> Identifier
instanceBinding (Identifier method) ty = Identifier (method <> "@" <> instanceHead ty)

-- | The binding that holds an instance's dictionary: @dict\@Show\@Coord@.
instanceDictionary :: TyName -> Ty -> Identifier
instanceDictionary (TyName cls) ty = Identifier ("dict@" <> cls <> "@" <> instanceHead ty)

-- | The field a dictionary holds a superclass's dictionary in. It is named
-- by the class as written, the way a method's field is, since an import
-- renames the class.
superLabel :: TyName -> Label
superLabel (TyName n) = Label ("$super@" <> baseName n)

-- | What the parser writes in that field: a name no source can write, which
-- names the class, and which the typechecker serves with its dictionary.
superName :: TyName -> Identifier
superName (TyName n) = Identifier ("$super@" <> n)

-- | What tells instances of one class apart: the name of the type each is
-- for, without its arguments.
-- | Where the prelude's spans are: far enough below zero that no span the
-- cache keeps, which is from where its unit starts, comes near. Nothing
-- shows a span there, and the cache does not move one. See
-- 'Parser.prelude'.
preludeOffset :: Int
preludeOffset = negate (2 ^ (50 :: Int))

-- | A place in the prelude, not in a file.
inPrelude :: Int -> Bool
inPrelude at = at < preludeOffset `div` 2

-- | A method's constraints of its own, on its own variables: traverse's
-- @Applicative f@.
ownConstraints :: Ty -> [(TyName, TyVar)]
ownConstraints = \case
  TConstrained _ constraints -> constraints
  _ -> []

instanceHead :: Ty -> Text
instanceHead = \case
  TNamed (TyName n) _ -> n
  TVar (TyVar n) -> n
  TInt -> "Int"
  TBool -> "Bool"
  TString -> "String"
  TChar -> "Char"
  TFloat -> "Float"
  TInt64 -> "Int64"
  TUnit -> "Unit"
  TArray _ -> "Array"
  _ -> "?"

-- | @test "count adds one" = (let n = count 1; perform check { .. });@
--
-- A test is a statement of a file's own block. It may perform 'testEffect'
-- and nothing else, and what it checks is reported when the file is tested.
--
-- A property is a test that takes arguments, which the harness makes up:
-- @property "add commutes" a b = perform equal { .. }@. Its parameters are
-- lambdas round its body, the way a binding's are.
--
-- A bench is written the way a property is, with one parameter, its size:
-- @bench "sum" n = perform equal { .. }@. The harness times it on Wasm at
-- sizes it chooses. See "Compiler.Bench".
data TestDecl a = TestDecl
  { testSpan :: Span,
    testTitle :: String,
    testKind :: TestKind,
    testBody :: Expr a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Whether a test takes arguments.
--
-- A property's body is its function bound to the name @property@, with the
-- signature it wrote, and then that name: @let property = \\a -> \\b ->
-- body; property@. So its signature is in the tree, where everything that
-- renames or checks a binding's signature finds it, and no program can
-- write the name, because it is a keyword.
data TestKind
  = Example
  | -- | How many parameters it names, so that many lambdas of the bound
    -- function are its own.
    Property Int
  | -- | A bench: a function of its size, bound the way a property's is.
    Bench
  deriving (Eq, Ord, Show)

-- | Whether a declaration is a bench, which @--bench@ times, and not a
-- test, which @--test@ runs.
isBench :: TestDecl a -> Bool
isBench t = testKind t == Bench

-- | The effect every program has, so a test has something to perform.
--
-- @check@ says whether something held. @equal@ says what came and what was
-- wanted, so a failure can show both. Its @a@ is its own, so one test can
-- compare an int and then a string.
testEffect :: EffectDecl
testEffect =
  EffectDecl
    { edSpan = Span 0 0,
      edName = Effect "test",
      edParams = [],
      edOps =
        [ OpSig (Span 0 0) (Operation "check") (TRecord [(Label "ok", TBool), (Label "title", TString)]) TUnit,
          OpSig
            (Span 0 0)
            (Operation "equal")
            (TRecord [(Label "got", TVar (TyVar "a")), (Label "title", TString), (Label "want", TVar (TyVar "a"))])
            TUnit
        ],
      edFile = Nothing
    }

-- | @type option<a> = < Some: a, None >@, which every program has.
--
-- It is built in so that a built-in operation can answer one: @get@ on an
-- array answers @None@ for an index that is not there. It is an alias like
-- any other, so a match on it and @==@ need nothing new. Nothing a program
-- declares may take its name or its cases.
-- | @Eq@: what @==@ compares. Every program has it, the way it has
-- 'optionType', and it has no methods and no instances anyone writes:
-- every type @==@ can walk is one, because the machines compare by looking
-- at the values. So @Eq a@ says only which types a binding may be used at,
-- and nothing is passed for it.
eqClass :: ClassDecl
eqClass =
  ClassDecl
    { cdSpan = Span 0 0,
      cdName = TyName "Eq",
      cdParam = TyVar "a",
      cdSupers = [],
      cdMethods = [],
      cdFile = Nothing
    }

-- | @Ordering@: what @compare@ answers. Every program has it, the way it
-- has 'optionType'.
-- | @type Step<o, i, a> = < Done: a, Waiting: { out: o, resume: i -> Step<o, i, a> } >@.
--
-- A program that answers one is driven by its host: the component exports
-- @start@ and @resume@, not @run@. @Waiting@ gives the host @out@ and
-- keeps @resume@ for the host's answer. @Done@ is the end. See
-- 'Compiler.Wasm.Emit.stepEntry'.
stepType :: TypeDecl
stepType =
  TypeDecl
    { tdSpan = Span 0 0,
      tdName = TyName "Step",
      tdParams = [o, i, a],
      tdType =
        TVariant
          [ (Label "Done", TVar a),
            ( Label "Waiting",
              TRecord
                [ (Label "out", TVar o),
                  (Label "resume", TFun [TVar i] (TNamed (TyName "Step") [TVar o, TVar i, TVar a]))
                ]
            )
          ],
      tdDefaults = [],
      tdDocs = noDocs,
      tdFile = Nothing
    }
  where
    o = TyVar "o"
    i = TyVar "i"
    a = TyVar "a"

-- | The types every program has.
builtinTypes :: [TypeDecl]
builtinTypes = [optionType, orderingType, stepType]

orderingType :: TypeDecl
orderingType =
  TypeDecl
    { tdSpan = Span 0 0,
      tdName = TyName "Ordering",
      tdParams = [],
      tdType = TVariant [(Label "Less", TUnit), (Label "Equal", TUnit), (Label "Greater", TUnit)],
      tdDefaults = [],
      tdDocs = noDocs,
      tdFile = Nothing
    }

-- | @class Ord a where Eq a { compare: a -> a -> Ordering }@, which every
-- program has. Unlike 'eqClass' a program writes instances of it for its
-- own types: an order is a choice a type makes, and @==@ is not.
ordClass :: ClassDecl
ordClass =
  ClassDecl
    { cdSpan = Span 0 0,
      cdName = TyName "Ord",
      cdParam = TyVar "a",
      cdSupers = [cdName eqClass],
      cdMethods =
        [ MethodSig
            { msSpan = Span 0 0,
              msName = Identifier "compare",
              msType = TFun [TVar (TyVar "a"), TVar (TyVar "a")] (TNamed (tdName orderingType) [])
            }
        ],
      cdFile = Nothing
    }

-- | The instances every program has, @Ord Int@, @Ord Bool@, @Ord Char@ and
-- @Ord Float@, each with the
-- bindings that are it, to go at the top of a block. A string has none:
-- ordering one is a decision, not an operator.
ordInstances :: [(InstanceDecl, Expr Span -> Expr Span)]
ordInstances =
  [ ordInstance TInt $ \x y ->
      If (node (Prim PLess [x, y])) (ordering "Less") (node (If (node (Prim PEq [x, y])) (ordering "Equal") (ordering "Greater"))),
    -- false comes before true.
    ordInstance TBool $ \x y ->
      If (node (Prim PEq [x, y])) (ordering "Equal") (node (If y (ordering "Less") (ordering "Greater"))),
    -- By number.
    ordInstance TChar $ \x y ->
      let code' e = node (Prim PCode [e])
       in If (node (Prim PLess [code' x, code' y])) (ordering "Less") (node (If (node (Prim PEq [x, y])) (ordering "Equal") (ordering "Greater"))),
    -- By value. A NaN is neither less nor equal, so it is Greater.
    ordInstance TFloat $ \x y ->
      If (node (Prim PLess [x, y])) (ordering "Less") (node (If (node (Prim PEq [x, y])) (ordering "Equal") (ordering "Greater"))),
    ordInstance TInt64 $ \x y ->
      If (node (Prim PLess [x, y])) (ordering "Less") (node (If (node (Prim PEq [x, y])) (ordering "Equal") (ordering "Greater")))
  ]
  where
    node = Expr (Span 0 0)
    ordering label = node (Variant (Label label) (node (Lit LUnit)))
    compare' = Identifier "compare"
    ordInstance ty body =
      let held = instanceBinding compare' ty
          dictionary = instanceDictionary (cdName ordClass) ty
          x = Identifier "$x"
          y = Identifier "$y"
          decl =
            InstanceDecl
              { inSpan = Span 0 0,
                inClass = cdName ordClass,
                inType = ty,
                inContext = [],
                inMethods = [(compare', held)],
                inDictionary = dictionary
              }
          -- The two that hold the rest have its span, so the block's span is
          -- still the one the program wrote.
          around rest = Expr (exprAnn rest)
          group rest =
            around
              rest
              ( LetRec
                  [RecBinding held Nothing [x, y] (node (body (node (Var x)) (node (Var y))))]
                  (around rest (Let dictionary Nothing (node (Record [(Label "compare", node (Var held))])) rest))
              )
       in (decl, group)

optionType :: TypeDecl
optionType =
  TypeDecl
    { tdSpan = Span 0 0,
      tdName = TyName "Option",
      tdParams = [TyVar "a"],
      tdType = TVariant [(Label "Some", TVar (TyVar "a")), (Label "None", TUnit)],
      tdDefaults = [],
      tdDocs = noDocs,
      tdFile = Nothing
    }

-- | The built-in cases that take no argument. The parser has to know them
-- before it reads a body, the way it knows a declared one.
builtinNullary :: [Label]
builtinNullary = [held | decl <- builtinTypes, TVariant cases <- [tdType decl], (held, TUnit) <- cases]

-- | @import "./list.hnd" (list, Cons, Nil, length as size);@
--
-- The path is relative to the file the import is written in. Each item
-- names something the other file declares or binds, in whichever namespace
-- has it, and may give it another name here.
--
-- @export import "./list.hnd" (list);@ passes what it imports on as well:
-- a file that imports this one may import it from here, under the name it
-- has here. A plain import is the file's own, and only the file sees it.
data ImportDecl = ImportDecl
  { idSpan :: Span,
    idPath :: String,
    -- | Where the path is written, for a message about the file.
    idPathSpan :: Span,
    idItems :: [ImportItem],
    -- | Whether it is written @export import@.
    idExport :: Bool
  }
  deriving (Eq, Ord, Show)

data ImportItem = ImportItem
  { iiSpan :: Span,
    -- | Which namespace the item names, when it says. With none it names
    -- every one the other file has the name in.
    iiKind :: Maybe ImportKind,
    iiName :: Text,
    iiAlias :: Maybe Text
  }
  deriving (Eq, Ord, Show)

-- | @import "./x.hnd" (type list, effect state, perform get, let size);@
--
-- Each is the keyword that declares or binds that kind of name. A name with
-- a capital is a case and nothing else, so a case needs none.
data ImportKind = KindType | KindEffect | KindOperation | KindValue
  deriving (Eq, Ord, Show)

kindKeyword :: ImportKind -> Text
kindKeyword = \case
  KindType -> "type"
  KindEffect -> "effect"
  KindOperation -> "perform"
  KindValue -> "let"

-- | The name an item has in the importing file.
importedAs :: ImportItem -> Text
importedAs item = maybe (iiName item) id (iiAlias item)

-- | A name without the part linking adds.
--
-- Linking files gives what one file defines a name the source cannot
-- write, @list#acc04cea51f2b7d3@, so it never meets a name another file wrote. What
-- reaches a person, or a host that knows an operation by name, is the part
-- before the @#@.
-- | The case a @_@ arm stands for, in a match on cases. It is no name a
-- case can have, and the resolve pass turns it into an arm for each case
-- the match does not name, so nothing after that sees it.
wildcardCase :: Label
wildcardCase = Label "_"

baseName :: Text -> Text
baseName = T.takeWhile (/= '#')

-- | The type of an operation's parameter or result, as written in a
-- signature. "Compiler.Typecheck" turns one of these into the type it infers
-- in, which also carries an effect row on every arrow.
data Ty
  = TInt
  | TBool
  | TString
  | -- | @Char@. One Unicode code point: a number from 0 to 0x10FFFF that is
    -- not a surrogate, 0xD800 to 0xDFFF. A machine may hold it the way it
    -- holds an int, but the typechecker keeps the two apart.
    TChar
  | -- | @Float@. A 64-bit IEEE 754 number. @+@, @-@, @*@, @/@ and the
    -- comparisons take two of these or two ints, and the typechecker decides
    -- which where they are written.
    TFloat
  | -- | @Int64@. A 64-bit integer that wraps, as @i64@ does. A whole-number
    -- literal is an @Int@ or an @Int64@, as the typechecker decides; one past
    -- 32 bits is always an @Int64@.
    TInt64
  | -- | @{ x : int, y : string }@. Closed: there is no row variable yet, so
    -- a record type names every field it has.
    TRecord [(Label, Ty)]
  | -- | @< Ok : int, Err : string >@. Closed, like a record: a variant type
    -- names every case it has. A case whose payload is @unit@ carries
    -- nothing.
    TVariant [(Label, Ty)]
  | -- | A declared type, by name, with its type arguments. @list<int>@ is
    -- a name and one argument; @point@ is a name and none.
    --
    -- A reference, not the shape itself, so a type may mention itself and
    -- stay a finite tree. What the name stands for is in the program's
    -- 'TypeTable', and 'expand' is what puts the arguments in.
    TNamed TyName [Ty]
  | -- | @array<int>@. Built in, and not a declared type: no alias could say
    -- what one is, because a value of it is one block of values a machine
    -- reads by position.
    TArray Ty
  | TUnit
  | TVar TyVar
  | -- | @f<a>@: a variable applied to arguments. The variable stands for a
    -- type that still takes them, such as @List@, which is what a class
    -- like @Functor@ is over.
    TApply TyVar [Ty]
  | -- | @A -> B -> C@: a function of every parameter before the last
    -- arrow, all at once. @A -> (B -> C)@ is a function of one parameter
    -- that answers a function.
    TFun [Ty] Ty
  | -- | @a -> String where Describe a@: a signature and the constraints it
    -- writes, each a class and the variable it is for. Only a binding's
    -- signature is one, and only at its top.
    TConstrained Ty [(TyName, TyVar)]
  deriving (Eq, Ord, Show)

-- | The built-in binary operators.
--
-- Every one takes two ints, except @++@ which takes two strings and @==@
-- which takes two of any one scalar type.
--
-- @&&@ and @\|\|@ are not here. They have to stop at the first operand when
-- that settles the answer, and an operand of this language may perform, so
-- the parser turns each one into an @if@ instead.
data PrimOp
  = PAdd
  | PSub
  | PMul
  | -- | @/@. Truncating division, the way WasmGC's @i32.div_s@ divides.
    --
    -- Dividing by zero is zero. @take@ and @drop@ already clamp rather than
    -- fail, so the language answers an edge rather than stopping, and every
    -- machine gives the same answer with no runtime error to report.
    PDiv
  | -- | @%@, the remainder @/@ leaves. It has the sign of the left side,
    -- the way @i32.rem_s@ does, so @-1 % 20@ is @-1@.
    --
    -- Anything @% 0@ is itself. With @a / 0@ being 0, that keeps
    -- @a == (a / b) * b + a % b@ true for every @b@.
    PMod
  | -- | @==@. It compares an int, a bool, a string or a unit. Not a record,
    -- a variant or a function.
    PEq
  | -- | @!=@. What @==@ compares, answered the other way round.
    PNotEq
  | PLess
  | PGreater
  | PLessEq
  | PGreaterEq
  | -- | @not b@. Written as a keyword and one atom, the way @length@ is.
    PNot
  | -- | @++@. The one operator that does not take two ints.
    PConcat
  | -- | @length s@. How many characters a string holds, not how many bytes.
    PLength
  | -- | @take s n@. The first @n@ characters, or all of them when @n@ is
    -- bigger than the string.
    PTake
  | -- | @drop s n@. Everything after the first @n@ characters, or nothing
    -- when @n@ is bigger than the string.
    PDrop
  | -- | @[a, b, c]@. Any number of operands, all of one type, and the array
    -- that holds them in order.
    PArray
  | -- | @size xs@. How many values the array holds.
    PSize
  | -- | @get xs i@. @Some@ of the value at @i@, counting from 0, or @None@
    -- when there is none there.
    PGet
  | -- | @set xs i v@. A copy with @v@ at @i@. An index that is not there
    -- gives back the array as it was.
    PSet
  | -- | @push xs v@. A copy with @v@ after the last value.
    PPush
  | -- | @slice xs from to@. The values from @from@ up to and not including
    -- @to@. Each end is clamped to the array, the way @take@ clamps, so it
    -- never fails.
    PSlice
  | -- | @append xs ys@. The values of both, @xs@ first.
    PAppend
  | -- | @repeat n v@. An array of @n@ copies of @v@, or none when @n@ is
    -- below one.
    PRepeat
  | -- | @to_int s@. @Some@ of the number a string spells, or @None@ when it
    -- spells none. See 'readInt'.
    PToInt
  | -- | @char_at s i@. @Some@ of character @i@, counting from 0, or @None@
    -- when there is none there. Characters, not bytes, the way @take@ counts.
    PCharAt
  | -- | @code c@. The number of a character.
    PCode
  | -- | @from_code n@. @Some@ of the character whose number is @n@, or
    -- @None@ when no character has it: below 0, above 0x10FFFF, or a
    -- surrogate. See 'isCharCode'.
    PFromCode
  | -- | @show_char c@. The string that holds the one character.
    PShowChar
  | -- | @to_float n@. The float with the int's value. Every 32-bit int has
    -- one exactly.
    PToFloat
  | -- | @truncate x@. The int part of a float, toward zero. A value past
    -- the int range is the nearest end of it, and NaN is 0, the way
    -- @i32.trunc_sat_f64_s@ answers.
    PTruncate
  | -- | @parse_float s@. @Some@ of the float a string spells, rounded to
    -- the nearest, or @None@ when it spells none. See 'readFloat'.
    PParseFloat
  | -- | @show_float x@. The shortest text that reads back as the same
    -- float. See 'showFloat'.
    PShowFloat
  | -- | @to_int64 n@. The same number, 64 bits wide.
    PToInt64
  | -- | @wrap_int n@. The low 32 bits of an @Int64@, as an @Int@.
    PWrapInt
  | -- | @parse_int64 s@. @Some@ of the number a string spells, or @None@
    -- when it spells none or one past 64 bits. See 'readInt64'.
    PParseInt64
  | -- | @show_int64 n@. The number in decimal.
    PShowInt64
  | -- | @truncate x@ where the typechecker said it answers an @Int64@. No
    -- program names it; see 'Compiler.Typecheck.widenInt64'.
    PTruncate64
  deriving (Eq, Ord, Show)

-- | What an operator takes, one type for each operand. The length of the
-- list is the operator's arity.
--
-- @==@ has no answer here. It compares two values of any one scalar type,
-- and the typechecker decides which where the comparison is written.
--
-- @[a, b, c]@ has no answer either. It takes any number of operands, and
-- the typechecker makes them one type.
--
-- An array operator's @a@ is one type in every operand and the result, so
-- the typechecker gives it one fresh variable for the whole operator.
primOperandTypes :: PrimOp -> Maybe [Ty]
primOperandTypes = \case
  PConcat -> Just [TString, TString]
  PEq -> Nothing
  PNotEq -> Nothing
  PArray -> Nothing
  PSize -> Just [arrayOf]
  PGet -> Just [arrayOf, TInt]
  PSet -> Just [arrayOf, TInt, element]
  PPush -> Just [arrayOf, element]
  PSlice -> Just [arrayOf, TInt, TInt]
  PAppend -> Just [arrayOf, arrayOf]
  PRepeat -> Just [TInt, element]
  PToInt -> Just [TString]
  PCharAt -> Just [TString, TInt]
  PCode -> Just [TChar]
  PFromCode -> Just [TInt]
  PShowChar -> Just [TChar]
  PToFloat -> Just [TInt]
  PTruncate -> Just [TFloat]
  PParseFloat -> Just [TString]
  PShowFloat -> Just [TFloat]
  PToInt64 -> Just [TInt]
  PWrapInt -> Just [TInt64]
  PParseInt64 -> Just [TString]
  PShowInt64 -> Just [TInt64]
  PTruncate64 -> Just [TFloat]
  PNot -> Just [TBool]
  -- A string is taken apart by a character count, so the two operands are
  -- not the same type. That is why this answers a list and not one type.
  PLength -> Just [TString]
  PTake -> Just [TString, TInt]
  PDrop -> Just [TString, TInt]
  _ -> Just [TInt, TInt]

-- | What an operator gives back. The arithmetic ones give an int, the
-- comparisons a bool.
primResultType :: PrimOp -> Ty
primResultType = \case
  PAdd -> TInt
  PSub -> TInt
  PMul -> TInt
  PDiv -> TInt
  PMod -> TInt
  PEq -> TBool
  PNotEq -> TBool
  PLess -> TBool
  PGreater -> TBool
  PLessEq -> TBool
  PGreaterEq -> TBool
  PNot -> TBool
  PConcat -> TString
  PLength -> TInt
  PTake -> TString
  PDrop -> TString
  PArray -> arrayOf
  PSize -> TInt
  PGet -> TNamed (tdName optionType) [element]
  PSet -> arrayOf
  PPush -> arrayOf
  PSlice -> arrayOf
  PAppend -> arrayOf
  PRepeat -> arrayOf
  PToInt -> TNamed (tdName optionType) [TInt]
  PCharAt -> TNamed (tdName optionType) [TChar]
  PCode -> TInt
  PFromCode -> TNamed (tdName optionType) [TChar]
  PShowChar -> TString
  PToFloat -> TFloat
  PTruncate -> TInt
  PParseFloat -> TNamed (tdName optionType) [TFloat]
  PShowFloat -> TString
  PToInt64 -> TInt64
  PWrapInt -> TInt
  PParseInt64 -> TNamed (tdName optionType) [TInt64]
  PShowInt64 -> TString
  PTruncate64 -> TInt64

-- | What an array operator's @a@ is called in its signature.
element :: Ty
element = TVar (TyVar "a")

arrayOf :: Ty
arrayOf = TArray element

-- | Only these may be generalised.
--
-- A record, a case or an array built only from values is a value too:
-- building it runs nothing, and there is nothing in the language it could share that a
-- later use could change. Without that, a record holding a function kept one
-- effect row for every use of it, and every function that called the field
-- had its effects joined to every other's through it.
isValue :: Expr a -> Bool
isValue (Expr _ body) = case body of
  Var _ -> True
  Lit _ -> True
  Lambda {} -> True
  Record fields -> all (isValue . snd) fields
  Spread base fields -> isValue base && all (isValue . snd) fields
  Variant _ payload -> isValue payload
  -- Nothing changes an array, so it shares nothing a later use could change.
  Prim PArray values -> all isValue values
  _ -> False

-- | Whether an operator is run by 'applyValuePrim' and not by 'applyPrim'.
-- An array operator is one, because what an array holds may be anything, a
-- function too. @to_int@, @char_at@ and @from_code@ are, because each
-- answers an option.
isValuePrim :: PrimOp -> Bool
isValuePrim = \case
  PToInt -> True
  PCharAt -> True
  PFromCode -> True
  PParseFloat -> True
  PParseInt64 -> True
  PArray -> True
  PSize -> True
  PGet -> True
  PSet -> True
  PPush -> True
  PSlice -> True
  PAppend -> True
  PRepeat -> True
  _ -> False

-- | The array operators a program calls as functions, by the name it calls
-- them. A binding of the same name hides one, so adding one breaks no
-- program that already uses the name.
builtinFunctions :: M.Map Identifier PrimOp
builtinFunctions =
  M.fromList
    [ (Identifier "size", PSize),
      (Identifier "get", PGet),
      (Identifier "set", PSet),
      (Identifier "push", PPush),
      (Identifier "slice", PSlice),
      (Identifier "append", PAppend),
      (Identifier "repeat", PRepeat),
      (Identifier "to_int", PToInt),
      (Identifier "char_at", PCharAt),
      (Identifier "code", PCode),
      (Identifier "from_code", PFromCode),
      (Identifier "show_char", PShowChar),
      (Identifier "to_float", PToFloat),
      (Identifier "truncate", PTruncate),
      (Identifier "parse_float", PParseFloat),
      (Identifier "show_float", PShowFloat),
      (Identifier "to_int64", PToInt64),
      (Identifier "wrap_int", PWrapInt),
      (Identifier "parse_int64", PParseInt64),
      (Identifier "show_int64", PShowInt64)
    ]

-- | The effect label. Handlers match on this.
newtype Effect = Effect Text
  deriving newtype (Eq, Ord, Show)

-- | One operation within an effect. @perform@ names this.
newtype Operation = Operation Text
  deriving newtype (Eq, Ord, Show)

-- | The name of one field of a record.
newtype Label = Label Text
  deriving newtype (Eq, Ord, Show)

-- | Fields in label order.
--
-- Two records with the same fields are the same record however they were
-- written, so everything that compares or lays out fields sorts them first.
sortFields :: [(Label, a)] -> [(Label, a)]
sortFields = sortOn fst

-- | The name of a type variable in a signature.
newtype TyVar = TyVar Text
  deriving newtype (Eq, Ord, Show)

newtype Identifier = Identifier Text
  deriving newtype (Eq, Ord, Show)

data Lit
  = LInt Int
  | LBool Bool
  | LString Text
  | LChar Char
  | LFloat Double
  | LInt64 Int64
  | LUnit
  deriving (Eq, Ord)

instance Show Lit where
  show (LInt i) = show i
  show (LBool True) = "true"
  show (LBool False) = "false"
  show (LString text) = show text
  show (LChar c) = charLiteral c
  show (LFloat x) = showFloat x
  show (LInt64 n) = show n
  show LUnit = "()"

-- | A character as it is written in the source: in single quotes, with the
-- escapes a string literal has. "Compiler.Print" writes one this way too.
charLiteral :: Char -> String
charLiteral c = "'" <> escapeChar '\'' c <> "'"

-- | One character inside a literal whose quote is @quote@. A control
-- character with a name is written by its name, and any other character
-- that does not print, such as a zero-width space, by its code point, so
-- none lands raw in a file.
escapeChar :: Char -> Char -> String
escapeChar quote = \case
  '\\' -> "\\\\"
  '\n' -> "\\n"
  '\t' -> "\\t"
  '\r' -> "\\r"
  '\a' -> "\\a"
  '\b' -> "\\b"
  '\f' -> "\\f"
  '\v' -> "\\v"
  c
    | c == quote -> ['\\', c]
    | c == ' ' || isPrint c -> [c]
    | otherwise -> "\\u{" <> showHex (fromEnum c) "}"

-- | A string's characters as they are written inside its quotes.
escapeString :: String -> String
escapeString = concatMap (escapeChar '"')

-- | Whether a number is the number of a character: 0 to 0x10FFFF, and not a
-- surrogate. Every machine asks this, so @from_code@ agrees on all of them.
isCharCode :: Int -> Bool
isCharCode n = n >= 0 && n <= 0x10FFFF && not (n >= 0xD800 && n <= 0xDFFF)

-- | The operations the built-in host implements.
--
-- Everything else that goes unhandled is an error under the test host and an
-- import in a component. One list, so all four machines agree.
isHostPrint :: Operation -> Bool
isHostPrint (Operation name) = baseName name `elem` ["print", "print_string"]

-- | The host takes a value and does nothing with it.
--
-- It exists so a payload shape can be tested without inventing a use for it.
-- A record argument has to go somewhere to be flattened, and this is where.
isHostDiscard :: Operation -> Bool
isHostDiscard (Operation name) = baseName name == "discard"

-- | What the host answers a read with.
--
-- It reads nothing, so every answer is the empty one of its kind. These
-- exist so an operation that __answers__ with something has somewhere to
-- come from. Every machine gives the same answer, so they still agree.
hostReads :: Operation -> Maybe Lit
hostReads (Operation name) = case baseName name of
  "read_string" -> Just (LString "")
  "read_int" -> Just (LInt 0)
  _ -> Nothing

-- | What a host writes when a program prints this value.
--
-- A string prints as its own text. Everything else prints as it is written
-- in the source, which is what 'Show' already gives.
printedForm :: Lit -> String
printedForm (LString text) = T.unpack text
printedForm (LChar c) = [c]
printedForm other = show other

-- | The shape an operator's operand takes, whichever machine produced it.
--
-- Three machines run the operators and they have to agree, so what @==@
-- means is written once. Each one turns its own value into this, and
-- 'applyPrim' is the only place that says what an operator does.
--
-- A record's fields are in label order everywhere they are built, so the
-- derived 'Eq' is the right comparison and no sorting happens here.
data Compared
  = ComparedLit Lit
  | ComparedRecord [(Label, Compared)]
  | ComparedVariant Label Compared
  | ComparedArray [Compared]
  deriving (Eq, Ord, Show)

-- | Run an operator on its operands.
--
-- One definition, because three machines run these and they have to agree.
-- 'Nothing' means an operand of the wrong shape or the wrong count, which
-- the typechecker rules out, so only a machine has to stay total.
--
-- @take@ and @drop@ clamp rather than fail. A count past the end of the
-- string is the whole string, and a count below zero is none of it, so
-- neither one needs an answer for a character that is not there. Dividing by
-- zero answers zero for the same reason.
applyPrim :: PrimOp -> [Compared] -> Maybe Lit
-- Any two values of one type, walked to the bottom. A record and a variant
-- are compared the way a scalar is, because the typechecker has already said
-- the two sides are one type and that every part of it can be compared.
applyPrim PEq [a, b] = Just (LBool (a == b))
applyPrim PNotEq [a, b] = Just (LBool (a /= b))
applyPrim op operands = case operands of
  [ComparedLit (LBool a)]
    | PNot <- op -> Just (LBool (not a))
  [ComparedLit (LChar c)] -> case op of
    PCode -> Just (LInt (fromEnum c))
    PShowChar -> Just (LString (T.singleton c))
    _ -> Nothing
  -- Characters are ordered by their numbers.
  [ComparedLit (LChar a), ComparedLit (LChar b)] -> case op of
    PLess -> Just (LBool (a < b))
    PGreater -> Just (LBool (a > b))
    PLessEq -> Just (LBool (a <= b))
    PGreaterEq -> Just (LBool (a >= b))
    _ -> Nothing
  [ComparedLit (LInt n)] -> case op of
    PToFloat -> Just (LFloat (fromIntegral n))
    -- An int is 32 bits on Wasm, so only its low 32 bits are its value.
    PToInt64 -> Just (LInt64 (fromIntegral (fromIntegral n :: Int32)))
    _ -> Nothing
  [ComparedLit (LInt64 n)] -> case op of
    PToFloat -> Just (LFloat (fromIntegral n))
    PWrapInt -> Just (LInt (fromIntegral (fromIntegral n :: Int32)))
    PShowInt64 -> Just (LString (T.pack (show n)))
    _ -> Nothing
  -- Int64 wraps, as i64 does. A division by zero is 0 and the remainder is
  -- what was divided, as for an int, and the one quotient past the range,
  -- the least value over -1, wraps to itself where i64.div_s would trap.
  [ComparedLit (LInt64 a), ComparedLit (LInt64 b)] -> case op of
    PAdd -> Just (LInt64 (a + b))
    PSub -> Just (LInt64 (a - b))
    PMul -> Just (LInt64 (a * b))
    PDiv
      | b == 0 -> Just (LInt64 0)
      | b == -1 -> Just (LInt64 (negate a))
      | otherwise -> Just (LInt64 (a `quot` b))
    PMod
      | b == 0 -> Just (LInt64 a)
      | b == -1 -> Just (LInt64 0)
      | otherwise -> Just (LInt64 (a `rem` b))
    PLess -> Just (LBool (a < b))
    PGreater -> Just (LBool (a > b))
    PLessEq -> Just (LBool (a <= b))
    PGreaterEq -> Just (LBool (a >= b))
    _ -> Nothing
  [ComparedLit (LFloat x)] -> case op of
    PTruncate -> Just (LInt (truncateFloat x))
    PTruncate64 -> Just (LInt64 (truncateFloat64 x))
    PShowFloat -> Just (LString (T.pack (showFloat x)))
    _ -> Nothing
  -- IEEE 754 arithmetic, which is what Double and f64 both do.
  [ComparedLit (LFloat a), ComparedLit (LFloat b)] -> case op of
    PAdd -> Just (LFloat (a + b))
    PSub -> Just (LFloat (a - b))
    PMul -> Just (LFloat (a * b))
    PDiv -> Just (LFloat (a / b))
    PLess -> Just (LBool (a < b))
    PGreater -> Just (LBool (a > b))
    PLessEq -> Just (LBool (a <= b))
    PGreaterEq -> Just (LBool (a >= b))
    _ -> Nothing
  [ComparedLit (LString a), ComparedLit (LString b)]
    | PConcat <- op -> Just (LString (a <> b))
  [ComparedLit (LString a)]
    | PLength <- op -> Just (LInt (T.length a))
  [ComparedLit (LString a), ComparedLit (LInt n)] -> case op of
    PTake -> Just (LString (T.take n a))
    PDrop -> Just (LString (T.drop n a))
    _ -> Nothing
  [ComparedLit (LInt a), ComparedLit (LInt b)] -> case op of
    PAdd -> Just (LInt (a + b))
    PSub -> Just (LInt (a - b))
    PMul -> Just (LInt (a * b))
    -- quot and not div, because i32.div_s truncates toward zero.
    PDiv -> Just (LInt (if b == 0 then 0 else a `quot` b))
    -- rem and not mod, for the same reason.
    PMod -> Just (LInt (if b == 0 then a else a `rem` b))
    PLess -> Just (LBool (a < b))
    PGreater -> Just (LBool (a > b))
    PLessEq -> Just (LBool (a <= b))
    PGreaterEq -> Just (LBool (a >= b))
    _ -> Nothing
  _ -> Nothing

-- | What an operator 'applyValuePrim' runs gives back, in a form every
-- machine can build its own value from.
data ValueAnswer v
  = AnswerInt Int
  | AnswerArray (Seq v)
  | AnswerSome v
  | -- | @Some@ of an int, which the machine builds itself.
    AnswerSomeInt Int
  | -- | @Some@ of a character, which the machine builds itself.
    AnswerSomeChar Char
  | -- | @Some@ of a float, which the machine builds itself.
    AnswerSomeFloat Double
  | -- | @Some@ of an @Int64@, which the machine builds itself.
    AnswerSomeInt64 Int64
  | AnswerNone
  deriving (Eq, Show)

-- | Run an array operator, or @to_int@, on its operands.
--
-- One definition, because every machine runs these and they have to agree,
-- the way 'applyPrim' is one. A machine says how to see an int, a string and
-- an array in its own values, and builds its own value from the answer.
--
-- Nothing fails. An index that is not there is @None@ for @get@ and no
-- change for @set@, @slice@ clamps both ends, and a string that is not a
-- number is @None@ for @to_int@. 'Nothing' is an operand of the wrong shape,
-- which the typechecker rules out.
applyValuePrim ::
  (v -> Maybe Int) ->
  (v -> Maybe Text) ->
  (v -> Maybe (Seq v)) ->
  PrimOp ->
  [v] ->
  Maybe (ValueAnswer v)
applyValuePrim asInt asString asArray op operands = case (op, operands) of
  (PToInt, [s]) -> maybe AnswerNone AnswerSomeInt . readInt <$> asString s
  (PCharAt, [s, i]) -> do
    text <- asString s
    at <- asInt i
    pure (if at < 0 || at >= T.length text then AnswerNone else AnswerSomeChar (T.index text at))
  (PFromCode, [n]) -> (\code -> if isCharCode code then AnswerSomeChar (toEnum code) else AnswerNone) <$> asInt n
  (PParseFloat, [s]) -> maybe AnswerNone AnswerSomeFloat . readFloat <$> asString s
  (PParseInt64, [s]) -> maybe AnswerNone AnswerSomeInt64 . readInt64 <$> asString s
  (PArray, _) -> Just (AnswerArray (Seq.fromList operands))
  (PSize, [xs]) -> AnswerInt . Seq.length <$> asArray xs
  (PGet, [xs, i]) -> do
    values <- asArray xs
    at <- asInt i
    pure (maybe AnswerNone AnswerSome (Seq.lookup at values))
  (PSet, [xs, i, v]) -> do
    values <- asArray xs
    at <- asInt i
    pure (AnswerArray (Seq.update at v values))
  (PPush, [xs, v]) -> AnswerArray . (Seq.|> v) <$> asArray xs
  (PSlice, [xs, from, to]) -> do
    values <- asArray xs
    start <- clamp values <$> asInt from
    end <- clamp values <$> asInt to
    pure (AnswerArray (Seq.take (end - start) (Seq.drop start values)))
  (PAppend, [xs, ys]) -> (\a b -> AnswerArray (a <> b)) <$> asArray xs <*> asArray ys
  (PRepeat, [n, v]) -> (\count -> AnswerArray (Seq.replicate (max 0 count) v)) <$> asInt n
  _ -> Nothing
  where
    clamp values = max 0 . min (Seq.length values)

-- | A machine's own value for an answer, given how it builds a literal, an
-- array and a variant, and what its unit is.
answerWith :: (Lit -> v) -> (Seq v -> v) -> (Label -> v -> v) -> v -> ValueAnswer v -> v
answerWith lit array variant unit = \case
  AnswerInt n -> lit (LInt n)
  AnswerArray values -> array values
  AnswerSome v -> variant (Label "Some") v
  AnswerSomeInt n -> variant (Label "Some") (lit (LInt n))
  AnswerSomeChar c -> variant (Label "Some") (lit (LChar c))
  AnswerSomeFloat x -> variant (Label "Some") (lit (LFloat x))
  AnswerSomeInt64 n -> variant (Label "Some") (lit (LInt64 n))
  AnswerNone -> variant (Label "None") unit

-- | The number a string spells: an optional @-@, then one or more of the
-- digits 0 to 9, and nothing else. No @+@, no space, and no other form.
--
-- An int is 32 bits on the WasmGC machine, so a number outside that range
-- spells none, and every machine agrees. Zeros in front are allowed, and
-- @-0@ is 0.
readInt :: Text -> Maybe Int
readInt text = do
  let (negative, digits) = case T.uncons text of
        Just ('-', rest) -> (True, rest)
        _ -> (False, text)
  if not (T.null digits) && T.all isDigit digits then Just () else Nothing
  -- Zeros in front add nothing, and what is left is short enough to read
  -- without overflow once it is known to have at most ten digits.
  let significant = T.dropWhile (== '0') digits
  if T.length significant > 10 then Nothing else Just ()
  let magnitude = T.foldl' (\n c -> n * 10 + toInteger (ord c - ord '0')) 0 significant
      value = if negative then negate magnitude else magnitude
  if value < -2147483648 || value > 2147483647 then Nothing else Just (fromInteger value)

-- | The number a string spells, the way 'readInt' reads one, within 64 bits.
readInt64 :: Text -> Maybe Int64
readInt64 text = do
  let (negative, digits) = case T.uncons text of
        Just ('-', rest) -> (True, rest)
        _ -> (False, text)
  if not (T.null digits) && T.all isDigit digits then Just () else Nothing
  let significant = T.dropWhile (== '0') digits
  if T.length significant > 19 then Nothing else Just ()
  let magnitude = T.foldl' (\n c -> n * 10 + toInteger (ord c - ord '0')) 0 significant
      value = if negative then negate magnitude else magnitude
  if value < toInteger (minBound :: Int64) || value > toInteger (maxBound :: Int64)
    then Nothing
    else Just (fromInteger value)

-- | The integer part of a float as an @Int64@, the way
-- @i64.trunc_sat_f64_s@ answers.
truncateFloat64 :: Double -> Int64
truncateFloat64 x
  | isNaN x = 0
  | x >= 9223372036854775807 = maxBound
  | x <= -9223372036854775808 = minBound
  | otherwise = truncate x

-- | The int part of a float, toward zero, the way @i32.trunc_sat_f64_s@
-- answers: past either end of the int range is that end, and NaN is 0.
truncateFloat :: Double -> Int
truncateFloat x
  | isNaN x = 0
  | x >= 2147483647 = 2147483647
  | x <= -2147483648 = -2147483648
  | otherwise = truncate x

-- | A float as @show_float@ writes it, and as an answer is written.
--
-- The digits are the fewest that read back as the same float, from
-- 'shortestDigits'. The WasmGC runtime's @$showFloat@ runs the same
-- algorithm, so the two agree on every float. Where the point goes follows JavaScript's @Number.prototype.toString@,
-- except that a whole number keeps @.0@, so a float never looks like an int:
-- @1.5@, @100.0@, @0.001@, @1e-7@, @1.5e+21@, @NaN@, @Infinity@.
showFloat :: Double -> String
showFloat x
  | isNaN x = "NaN"
  | isInfinite x = if x > 0 then "Infinity" else "-Infinity"
  | x == 0 = if isNegativeZero x then "-0.0" else "0.0"
  | x < 0 = '-' : positive (negate x)
  | otherwise = positive x
  where
    positive v =
      let (digits, n) = shortestDigits v
          ds = concatMap show digits
          k = length ds
       in if k <= n && n <= 21
            then ds <> replicate (n - k) '0' <> ".0"
            else
              if 0 < n && n <= 21
                then take n ds <> "." <> drop n ds
                else
                  if -6 < n && n <= 0
                    then "0." <> replicate (negate n) '0' <> ds
                    else
                      let e = n - 1
                          mantissa = case ds of
                            [d] -> [d]
                            d : rest -> d : '.' : rest
                            [] -> "0"
                       in mantissa <> "e" <> (if e < 0 then "-" else "+") <> show (abs e)

-- | A float as the printer writes a literal: the fewest digits, with an
-- exponent below 0.0001 and from 1e16 up, the way Python writes one, so
-- @1e20@ stays short. A literal too big for a float is infinity, and is
-- written as one that still is.
floatSource :: Double -> String
floatSource x
  | isInfinite x = if x > 0 then "1e999" else "-1e999"
  | x == 0 || isNaN x = showFloat x
  | x < 0 = '-' : positive (negate x)
  | otherwise = positive x
  where
    positive v =
      let (digits, n) = shortestDigits v
          ds = concatMap show digits
          power = n - 1
       in if power < -4 || power >= 16
            then
              ( case ds of
                  d : rest@(_ : _) -> d : '.' : rest
                  _ -> ds
              )
                <> "e"
                <> show power
            else showFloat v

-- | The fewest digits that read back as a positive float, and where the
-- point goes: @0.d1d2...@ times @10^k@. This is Burger and Dybvig's free
-- format algorithm, as GHC's 'Numeric.floatToDigits' runs it, except that
-- a float whose mantissa is even may be named by the point halfway to the
-- next one, since reading rounds a tie to even. So @1e23@ is @1e+23@, as in
-- JavaScript, and not @9.999999999999999e+22@.
--
-- x is @r / s@, and the floats either side are @(r + up) / s@ and
-- @(r - dn) / s@. The runtime's @$showFloat@ does each step the same way.
shortestDigits :: Double -> ([Int], Int)
shortestDigits x = (digits r0' up0' dn0', k)
  where
    bits = castDoubleToWord64 x
    biased = fromIntegral (bits `shiftR` 52) :: Int
    fraction = toInteger (bits .&. 0xFFFFFFFFFFFFF)
    (f, e)
      | biased == 0 = (fraction, -1074)
      | otherwise = (fraction + 2 ^ (52 :: Int), biased - 1075)
    evenMantissa = even f
    lowest = 2 ^ (52 :: Int)
    (r, s, up, dn)
      | e >= 0, f == lowest = (f * 2 ^ (e + 2), 4, 2 ^ (e + 1), 2 ^ e)
      | e >= 0 = (f * 2 ^ (e + 1), 2, 2 ^ e, 2 ^ e)
      | e > -1074, f == lowest = (f * 4, 2 ^ (2 - e), 2, 1)
      | otherwise = (f * 2, 2 ^ (1 - e), 1, 1)
    -- k is the least n with the float above, or the point halfway to it,
    -- below 10^n. The estimate is low by one or two, never high, so this
    -- counts up to it.
    estimate = floor (fromIntegral (e + floorLog2 f) * (0.30102999566398114 :: Double)) - 1 :: Int
    floorLog2 n = length (takeWhile (> 1) (iterate (`div` 2) n))
    k = until fitsAt (+ 1) estimate
    fitsAt n
      | n >= 0 = below (r + up) (s * 10 ^ n)
      | otherwise = below ((r + up) * 10 ^ negate n) s
    below a b = if evenMantissa then a < b else a <= b
    (s', r0', up0', dn0')
      | k >= 0 = (s * 10 ^ k, r, up, dn)
      | otherwise = let t = 10 ^ negate k in (s, r * t, up * t, dn * t)
    digits rn upN dnN =
      let (d, rn') = (rn * 10) `quotRem` s'
          upN' = upN * 10
          dnN' = dnN * 10
          low = if evenMantissa then rn' <= dnN' else rn' < dnN'
          high = if evenMantissa then rn' + upN' >= s' else rn' + upN' > s'
       in case (low, high) of
            (True, False) -> [fromInteger d]
            (False, True) -> [fromInteger d + 1]
            (True, True) -> [if rn' * 2 < s' then fromInteger d else fromInteger d + 1]
            (False, False) -> fromInteger d : digits rn' upN' dnN'

-- | The float a string spells, rounded to the nearest, ties to even: an
-- optional @-@, one or more digits, then optionally a @.@ and one or more
-- digits, then optionally an @e@ or @E@, an optional sign and one or more
-- digits. Nothing else, not even a space. This is JSON's number with zeros in
-- front allowed.
--
-- The WasmGC runtime's @$parseFloat@ reads the same text. It keeps 800
-- significant digits and one more for any that follow and are not zero,
-- which cannot change where the nearest float is, so here the value is exact.
readFloat :: Text -> Maybe Double
readFloat text = do
  let (negative, afterSign) = case T.uncons text of
        Just ('-', rest) -> (True, rest)
        _ -> (False, text)
      (whole, afterWhole) = T.span isDigit afterSign
  if T.null whole then Nothing else Just ()
  (fraction, afterFraction) <- case T.uncons afterWhole of
    Just ('.', rest) ->
      let (ds, rest') = T.span isDigit rest
       in if T.null ds then Nothing else Just (ds, rest')
    _ -> Just ("", afterWhole)
  exponent' <- case T.uncons afterFraction of
    Just (e, rest)
      | e == 'e' || e == 'E' -> do
          let (sign, digits) = case T.uncons rest of
                Just ('-', more) -> (-1, more)
                Just ('+', more) -> (1, more)
                _ -> (1, rest)
          if not (T.null digits) && T.all isDigit digits then Just () else Nothing
          -- A longer exponent than this says zero or infinity either way.
          let capped = T.foldl' (\n c -> min 100000 (n * 10 + (ord c - ord '0'))) 0 digits
          Just (sign * capped)
    Nothing -> Just 0
    _ -> Nothing
  let allDigits = T.dropWhile (== '0') (whole <> fraction)
      significant = T.dropWhileEnd (== '0') allDigits
      -- The value is significant * 10^scale.
      scale = exponent' - T.length fraction + (T.length allDigits - T.length significant)
      count = T.length significant
      magnitude = T.foldl' (\n c -> n * 10 + toInteger (ord c - ord '0')) 0 significant
      value
        | T.null significant = 0
        | count + scale > 310 = 1 / 0
        | count + scale < -330 = 0
        | scale >= 0 = fromRational (fromInteger (magnitude * 10 ^ scale))
        | otherwise = fromRational (fromInteger magnitude / fromInteger (10 ^ negate scale))
  Just (if negative then negate value else value)
