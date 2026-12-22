{-# LANGUAGE OverloadedStrings #-}

-- | The syntax tree, back as source.
--
-- One line when it fits inside 'width', and a broken form when it does not.
-- Every construct works the same way: render it flat, and take that if it
-- fits. See 'group'.
--
-- __Comments are not in the tree__, so they are read from the source again
-- and put back before the declaration or the statement that follows them.
-- See 'attach'. A comment inside an expression moves to the statement it is
-- in, which is the one thing here that does not put text back where it was.
--
-- __The parser desugars__, and this puts every one of them back. @let f x y
-- = e@ is two lambdas, a record pattern is a run of field reads, and a match
-- on a value is an @if@ chain over @==@. Each is found by its shape and not
-- by the names in it, so a program written the long way comes out the short
-- way. That is the one thing here that changes a program rather than laying
-- it out.
--
-- Printing a printed program gives the same text again, and every case file
-- is already in that form. "PrintSpec" checks both.
module Compiler.Print (printProgram, printExpr, printType, typeDecl, declaredField, effectSignature, comments) where

import Compiler.Types
  ( Arm (..),
    ClassDecl (..),
    Clause (..),
    Effect (..),
    EffectDecl (..),
    Expr (..),
    ExprF (..),
    Handler (..),
    Identifier (..),
    ImportDecl (..),
    ImportItem (..),
    InstanceDecl (..),
    Label (..),
    Lit (..),
    MemberComments (..),
    MethodSig (..),
    OpSig (..),
    Operation (..),
    PrimOp (..),
    Program (..),
    RecBinding (..),
    Span (..),
    TestDecl (..),
    TestKind (..),
    Ty (..),
    TyName (..),
    TyVar (..),
    TypeDecl (..),
    TypeDocs (..),
    builtinFunctions,
    charLiteral,
    escapeString,
    floatSource,
    kindKeyword,
    testEffect,
    wildcardCase,
  )
import Data.Char (isSpace)
import Data.Foldable (toList)
import Data.List (intercalate, sortOn)
import Data.Map qualified as M
import Data.Maybe (fromMaybe, isNothing)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T

-- | What a line is allowed to hold.
width :: Int
width = 80

-- | What the printer needs besides the tree.
--
-- The comments to put back, by the offset of the thing they sit in front of,
-- and what to call each name the parser invented. The names stay in the tree
-- while it prints, because the shape of a desugared @match@ is found by
-- looking for them.
data Env = Env
  { envBefore :: M.Map Int [String],
    envNames :: M.Map Text String,
    -- | The instances, by the binding of each method, and that method's
    -- name. An instance is a group in the block, written back as one.
    envInstances :: M.Map Identifier (InstanceDecl, Identifier),
    -- | The instances' dictionaries, which the parser made and nothing
    -- wrote.
    envDictionaries :: S.Set Identifier,
    -- | Where each binding written with @export@ starts: see 'pExports'.
    envExports :: S.Set Int
  }

-------------------------------------------------------------------------------
-- the whole file
-------------------------------------------------------------------------------

-- | A whole program, as source, with its comments back in place.
printProgram :: Text -> Program Span -> String
printProgram source program =
  concatMap declaration declared
    <> (if libraryEnd body then "" else fileBlock env body <> "\n")
    <> unlines trailing
  where
    body = pBody program
    -- A test is not in the tree, so it goes back where it was written the
    -- way a comment does: in front of the statement after it. A test is
    -- only ever in the file's own block, so it is never indented.
    --
    -- A comment inside a test belongs to a statement inside it, and
    -- anything outside every test to a statement outside them all. Without
    -- that, a test would belong to its own first statement, which is only
    -- printed when the test is.
    -- A comment inside a type's field or case list is printed there, by
    -- 'typeDecl'.
    allComments = [c | c <- comments source, not (inType (fst c))]
    inType at = or [at > from && at < from + docsLength (tdDocs d) | d <- pTypes program, let from = spanStart (tdSpan d)]
    within (Span from to) at = at > from && at < to
    insideAny at = any (\t -> within (testSpan t) at) (pTests program)
    inner =
      [ attach source [c | c <- allComments, within (testSpan t) (fst c)] (exprStops (testBody t))
      | t <- pTests program
      ]
    outerSaid =
      sortOn fst $
        [c | c <- allComments, not (insideAny (fst c))]
          <> concatMap snd inner
          <> [(spanStart (testSpan t), testDecl env t) | t <- pTests program]
          <> [(at, text) | (at, text) <- declaredAll, at > blockStart]
    (outerBefore, orphans) = attach source outerSaid (stops program)
    before = M.unions (spacedOut : outerBefore : map fst inner)
    -- One blank line in front of each thing at the top of the file, and
    -- none between two imports. See 'spaced'.
    topStops = sortOn id (map fst declared <> topChain body)
    importStarts = S.fromList (map (spanStart . idSpan) (pImports program))
    spacedOut =
      M.fromList
        [ (at, spaced (i == 0 || (S.member at importStarts && S.member previous importStarts)) (M.findWithDefault [] at outerBefore))
        | (i, at, previous) <- zip3 [0 :: Int ..] topStops (-1 : topStops)
        ]
    -- The statements of the file's own block, which are at the top: not
    -- those of a block inside one.
    topChain e
      | libraryEnd e = []
      | Let held _ _ next <- exprBody e, held `S.member` envDictionaries env = topChain next
      | Just _ <- asValueMatch env e = [spanStart (exprAnn e)]
      | otherwise =
          spanStart (exprAnn e) : case exprBody e of
            Let _ _ _ next -> topChain next
            LetRec _ next -> topChain next
            _ -> []
    trailing = map snd orphans
    env =
      Env
        before
        (M.unions (nameTable body : map (nameTable . testBody) (pTests program)))
        (M.fromList [(held, (i, method)) | i <- pInstances program, (method, held) <- inMethods i])
        (S.fromList (map inDictionary (pInstances program)))
        exports
    -- The parser takes a type and an effect in any order, and keeps each in
    -- its own list. Sorting by offset gives the order the source had. One
    -- written after the block started goes back among its statements, the
    -- way a test does.
    declared = sortOn fst [(at, text) | (at, text) <- declaredAll, at <= blockStart]
    declaredAll =
      [(spanStart (idSpan d), importDecl d) | d <- pImports program]
        <> [(spanStart (tdSpan d), exported (tdSpan d) <> typeDecl d) | d <- pTypes program]
        <> [(spanStart (edSpan d), exported (edSpan d) <> effectSignature d) | d <- pDecls program, d /= testEffect]
        <> [(spanStart (cdSpan d), exported (cdSpan d) <> classDecl d) | d <- pClasses program]
    exports = S.fromList (pExports program)
    exported at = if S.member (spanStart at) exports then "export " else ""
    blockStart = spanStart (exprAnn body)
    declaration (at, text) = lead env at <> text <> "\n"

-- | What goes in front of a thing at the top of the file, with one blank
-- line in front of each declaration, test and statement: comments, then
-- what they are about, with the blank line above the comments. A blank line
-- the source had among them stays, and several are one.
--
-- The flag is for the first thing in the file, and an import after an
-- import, which have none in front of them.
spaced :: Bool -> [String] -> [String]
spaced joined said = concat (zipWith chunk [0 :: Int ..] (chunks said))
  where
    chunk i lines' =
      ["" | not (i == 0 && joined)] <> collapse (dropWhile null lines')
    -- A run of comments ends at what they are in front of: a test or a
    -- declaration in the list, or the statement after it.
    chunks xs = case break isItem xs of
      (comments', item : rest) -> (comments' <> [item]) : chunks rest
      (comments', []) -> [comments']
    isItem line = not (null line) && not ("--" `isPrefixOfS` line) && not ("{-" `isPrefixOfS` line)
    isPrefixOfS a b = take (length a) b == a
    collapse = \case
      "" : "" : rest -> collapse ("" : rest)
      x : rest -> x : collapse rest
      [] -> []

-- | Where a file's block stops: the @()@ the parser put at the end of a
-- library, or the @main@ it put at the end of a program, each with nothing
-- written under it. It is not printed.
libraryEnd :: Expr Span -> Bool
libraryEnd (Expr at body) = case body of
  Lit LUnit -> spanStart at == spanEnd at
  Var _ -> spanStart at == spanEnd at
  _ -> False

-- | @test "title" = body@, laid out the way a binding is, and a property
-- or a bench with its parameters and its signature, the way a binding has
-- them.
testDecl :: Env -> TestDecl Span -> String
testDecl env t = case testKind t of
  Example -> header env "test" title Nothing False 0 (testBody t)
  Property count -> function "property" count
  Bench -> function "bench" 1
  where
    function word count
      | Let _ said bound _ <- exprBody (testBody t) =
          let (params, core) = lambdas bound
           in if length params == count
                then header env word (unwords (title : map (spell env) params)) said False 0 core
                else header env "test" title Nothing False 0 (testBody t)
      | otherwise = header env "test" title Nothing False 0 (testBody t)
    title = literalText (LString (T.pack (testTitle t)))

-- | @import "./list.hnd" (list, Cons, length as size)@, with @export@ in
-- front when it passes them on.
--
-- One that does not fit in 'width' puts its names on the lines after it,
-- as many to a line as fit, and the bracket that closes them on its own:
--
-- > import "./app.hnd" (
-- >   App, Layout, layout, opening, step_app,
-- >   campaign_level, loaded
-- > )
importDecl :: ImportDecl -> String
importDecl decl
  | fits 0 flat = flat
  | otherwise = opening <> "(\n" <> intercalate ",\n" (map ("  " <>) (packed names)) <> "\n)"
  where
    opening = (if idExport decl then "export " else "") <> "import " <> show (idPath decl) <> " "
    names = map item (idItems decl)
    flat = opening <> "(" <> intercalate ", " names <> ")"
    -- Each line takes names while it fits, and always takes one.
    packed [] = []
    packed (first : rest) = go first rest
      where
        go line [] = [line]
        go line (next : more)
          | fits 0 ("  " <> line <> ", " <> next <> ",") = go (line <> ", " <> next) more
          | otherwise = line : go next more
    item one =
      T.unpack (maybe "" ((<> " ") . kindKeyword) (iiKind one) <> iiName one <> maybe "" (" as " <>) (iiAlias one))

-- | One expression, with no comments. For a message or a test.
printExpr :: Expr Span -> String
printExpr e = block (Env mempty (nameTable e) mempty mempty mempty) False 0 e

-- | What a name is called in the output. A name the parser invented and
-- nothing reads prints as @_@, which no arm and no binding has to say.
spell :: Env -> Identifier -> String
spell env (Identifier name) = case M.lookup name (envNames env) of
  Just replacement -> replacement
  Nothing
    | made name -> "_"
    | otherwise -> T.unpack name

-- | A name no source can spell, so the parser made it up.
made :: Text -> Bool
made = T.isPrefixOf "$"

-- | Whatever goes in front of the thing at this offset: its comments, and a
-- blank line where the source had one.
lead :: Env -> Int -> String
lead env offset = leadLines 0 (saidBefore env offset)

saidBefore :: Env -> Int -> [String]
saidBefore env offset = fromMaybe [] (M.lookup offset (envBefore env))

-- | The lines in front of something, each padded to its column. A blank
-- line stays blank, and takes no padding with it.
leadLines :: Int -> [String] -> String
leadLines col said =
  concat [(if null line then "" else pad col) <> line <> "\n" | line <- said]

typeDecl :: TypeDecl -> String
typeDecl decl
  | commented = "type " <> name <> " =\n" <> withComments 2
  | otherwise = group 0 shape
  where
    TyName spelled = tdName decl
    name = T.unpack spelled <> typeParams (tdParams decl)
    start = "type " <> name <> " = "
    shape inner
      | inner = start <> body (length start)
      | otherwise = "type " <> name <> " =\n  " <> body 2
    -- A record with defaults writes each after its field's type, and breaks
    -- the way any record type does.
    body col = case tdType decl of
      TRecord fields
        | not (null (tdDefaults decl)) ->
            group col (\inner -> listShape (defaulted inner) col "{" "}" fields inner)
      ty -> printType col 0 ty
    -- A list with a comment in it has one field to a line, with each
    -- comment on a line of its own above the field it is in front of.
    docs = tdDocs decl
    written' (Label l) = T.takeWhile (/= '#') l
    comments' label = lookup (written' label) (docsMembers docs)
    commented =
      any (\(_, c) -> any (not . T.null) (mcBefore c) || mcAfter c /= Nothing) (docsMembers docs)
        || any (not . T.null) (docsClosing docs)
    withComments col = case tdType decl of
      TRecord fields -> listed col "{" "}" (defaulted False) fields
      TVariant cases -> listed col "<" ">" caseText cases
      ty -> pad col <> printType col 0 ty
    listed col open close one entries =
      concat
        [ commentLines col (maybe [] mcBefore (comments' label))
            <> pad col
            <> (if i == 0 then open else ",")
            <> " "
            <> one (col + 2) entry
            <> maybe "" (\c -> " " <> T.unpack c) (mcAfter =<< comments' label)
            <> "\n"
        | (i, entry@(label, _)) <- zip [0 :: Int ..] entries
        ]
        <> commentLines col (docsClosing docs)
        <> pad col
        <> close
    commentLines col = concatMap (\c -> if T.null c then "\n" else pad col <> T.unpack c <> "\n")
    defaulted = fieldWithDefault decl

-- | One field of a declared record, with its default if it has one: @look:
-- String = ""@.
fieldWithDefault :: TypeDecl -> Bool -> Int -> (Label, Ty) -> String
fieldWithDefault decl inner at field@(label, _) = case lookup label (tdDefaults decl) of
  Nothing -> fieldText at field
  Just e ->
    let opening = fieldText at field <> " = "
        env = Env mempty (nameTable e) mempty mempty mempty
     in opening <> expr env inner at (at + length opening) 0 e

-- | The field of a declared record with this name, the way the declaration
-- writes it, by the name its file gives it.
declaredField :: TypeDecl -> Text -> Maybe String
declaredField decl wanted = case tdType decl of
  TRecord fields -> case [field | field@(Label l, _) <- fields, T.takeWhile (/= '#') l == wanted] of
    (field : _) -> Just (group 0 (\inner -> fieldWithDefault decl inner 0 field))
    [] -> Nothing
  _ -> Nothing

-- | @effect console { print : int -> unit, read : unit -> int }@
-- | @<a, b>@, or nothing when a declaration takes none. A type and an effect
-- write their parameters the same way.
typeParams :: [TyVar] -> String
typeParams params
  | null params = ""
  | otherwise = "<" <> intercalate ", " [T.unpack name | TyVar name <- params] <> ">"

effectSignature :: EffectDecl -> String
effectSignature decl = group 0 shape
  where
    Effect spelled = edName decl
    name = T.unpack spelled <> typeParams (edParams decl)
    shape flat
      | flat = "effect " <> name <> " { " <> intercalate ", " signatures <> " }"
      | otherwise =
          "effect "
            <> name
            <> " {\n  "
            <> intercalate ",\n  " signatures
            <> "\n}"
    signatures = map signature (edOps decl)
    signature sig =
      let Operation operation = opName sig
       in T.unpack operation
            <> ": "
            <> printType 2 1 (opParam sig)
            <> " -> "
            <> printType 2 0 (opResult sig)

-- | @class Show a { show: a -> String }@, laid out the way an effect is.
classDecl :: ClassDecl -> String
classDecl decl = group 0 shape
  where
    TyName spelled = cdName decl
    TyVar param = cdParam decl
    name =
      T.unpack spelled
        <> " "
        <> T.unpack param
        <> case cdSupers decl of
          [] -> ""
          supers -> " where " <> intercalate ", " [T.unpack s <> " " <> T.unpack param | TyName s <- supers]
    shape flat
      | flat = "class " <> name <> " { " <> intercalate ", " signatures <> " }"
      | otherwise = "class " <> name <> " {\n  " <> intercalate ",\n  " signatures <> "\n}"
    signatures =
      [ T.unpack method <> ": " <> printType 2 0 (msType sig)
      | sig <- cdMethods decl,
        let Identifier method = msName sig
      ]

-------------------------------------------------------------------------------
-- types
-------------------------------------------------------------------------------

-- | A type at a column and a level. Level 1 brackets an arrow, which is what
-- an operation's parameter and the left of an arrow both need.
printType :: Int -> Int -> Ty -> String
printType col level ty = case ty of
  TInt -> "Int"
  TBool -> "Bool"
  TString -> "String"
  TChar -> "Char"
  TFloat -> "Float"
  TInt64 -> "Int64"
  TUnit -> "Unit"
  TVar (TyVar name) -> T.unpack name
  TApply (TyVar name) args ->
    T.unpack name <> "<" <> intercalate ", " (map (printType col 0) args) <> ">"
  TNamed (TyName name) [] -> T.unpack name
  TNamed (TyName name) args ->
    T.unpack name <> "<" <> intercalate ", " (map (printType col 0) args) <> ">"
  TArray held -> "Array<" <> printType col 0 held <> ">"
  TRecord [] -> "{}"
  TVariant [] -> "<>"
  TRecord fields -> group col (listShape fieldText col "{" "}" fields)
  TVariant cases -> group col (listShape caseText col "<" ">" cases)
  -- Every parameter, then the answer. A function in either place is in
  -- brackets, because an arrow chain is one function of every parameter.
  TFun from to ->
    wrapType (level > 0) (concatMap (\param -> printType col 1 param <> " -> ") from <> printType col 1 to)
  TConstrained inner constraints ->
    printType col level inner
      <> " where "
      <> intercalate ", " [T.unpack c <> " " <> T.unpack v | (TyName c, TyVar v) <- constraints]

-- | @{ x : int, y : int }@ on one line, or one field to a line with the
-- comma in front, which is where the eye looks for it.
--
-- The first argument writes one entry. A record field and a variant case
-- differ only there, because a case that carries a unit writes its name
-- alone.
listShape ::
  (Int -> (Label, Ty) -> String) ->
  Int ->
  String ->
  String ->
  [(Label, Ty)] ->
  Bool ->
  String
listShape one col open close fields inner
  | inner = open <> " " <> intercalate ", " (map (one col) fields) <> " " <> close
  | otherwise =
      open
        <> " "
        <> intercalate ("\n" <> pad col <> ", ") (map (one (col + 2)) fields)
        <> "\n"
        <> pad col
        <> close

-- | @x : int@. A field always says what it holds, even when that is a unit.
fieldText :: Int -> (Label, Ty) -> String
fieldText at (Label name, held) = T.unpack name <> ": " <> printType at 0 held

-- | @Ok : int@, or @Nil@ for a case that carries a unit. That is the form
-- the parser reads back, and the arm for it needs no pattern either.
caseText :: Int -> (Label, Ty) -> String
caseText _ (Label name, TUnit) = T.unpack name
caseText at pair = fieldText at pair

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

-- | The bindings, each on its own line, then the expression they are for.
--
-- A block sets the home column: everything a statement breaks over is
-- indented from there, and not from wherever inside the line the thing that
-- broke happened to start. That is what keeps a nested record or a long
-- operator run from walking off the right of the page.
block :: Env -> Bool -> Int -> Expr Span -> String
block = blockIn False

-- | The block a file is: its declarations, one after another, with
-- nothing between them. A @;@ only splits the statements of a block
-- inside one.
fileBlock :: Env -> Expr Span -> String
fileBlock env = blockIn True env False 0

blockIn :: Bool -> Env -> Bool -> Int -> Expr Span -> String
blockIn file env flat home e = case exprBody e of
  -- An instance's dictionary starts where the statement after it does, and
  -- has nothing of its own in front of it. The statement says what it has.
  Let held _ _ rest | held `S.member` envDictionaries env -> blockIn file env flat home rest
  _ -> saidHere home (saidBefore env (offsetOf e)) <> blockAfterSaid file env flat home e

-- | A block, once what is said in front of it is written.
blockAfterSaid :: Bool -> Env -> Bool -> Int -> Expr Span -> String
blockAfterSaid file env flat home e = laidOut
  where
    -- Where a library's block stops, past an instance's dictionary, which
    -- nothing wrote.
    ends rest = case exprBody rest of
      Let held _ _ next | held `S.member` envDictionaries env -> ends next
      _ -> libraryEnd rest
    laidOut = case exprBody e of
      _ | Just (subject, arms) <- asValueMatch env e -> valueMatch env flat home subject arms
      Let (Identifier "_") Nothing bound rest
        | not (occurs "_" rest) -> statement (expr env flat home home 0 bound) rest
      Let held said bound rest -> statement (binding env flat home (exportedHere <> "let") held said bound) rest
      LetRec bindings@(first : _) rest
        | Just (decl, _) <- M.lookup (rbName first) (envInstances env) ->
            declaration (instanceDecl env home decl bindings) rest
      LetRec bindings rest ->
        statement (recursiveBinding env flat home (exportedHere <> "let rec") bindings) rest
      _ -> expr env flat home home 0 e

    exportedHere = if S.member (offsetOf e) (envExports env) then "export " else ""

    -- An instance ends with its brace, the way a type does, so nothing
    -- separates it from what comes after.
    declaration line rest
      | ends rest = line
      | otherwise = line <> "\n" <> pad home <> blockIn file env flat home rest

    statement line rest
      | file = declaration line rest
      | ends rest = line <> ";"
      | flat = line <> "; " <> block env flat home rest
      | otherwise = line <> ";\n" <> pad home <> block env flat home rest

-- | The comments in front of a block, where the caller has already written
-- the padding of the first line.
--
-- A comment needs a line of its own, so a block that has one is never flat:
-- 'fits' turns down anything with a newline in it, and every flat form is
-- chosen by 'group'.
saidHere :: Int -> [String] -> String
saidHere home said
  | null said = ""
  | otherwise = intercalate ("\n" <> pad home) said <> "\n" <> pad home

-- | A statement's offset, which is how a comment finds it.
offsetOf :: Expr Span -> Int
offsetOf = spanStart . exprAnn

-- | @let f x y = e@, or @export let f x y = e@: the opening word is
-- given. The lambdas the parser made are parameters again.
binding :: Env -> Bool -> Int -> String -> Identifier -> Maybe Ty -> Expr Span -> String
binding env flat home opening held said bound =
  header env opening (unwords (spell env held : map (spell env) params)) said flat home core
  where
    (params, core) = lambdas bound

-- | @instance Show Coord { show c = .. }@, from the group its methods are.
-- Each method is laid out the way a binding is, its name where the @let@
-- would be.
instanceDecl :: Env -> Int -> InstanceDecl -> [RecBinding (Expr Span)] -> String
instanceDecl env home decl bindings = group home shape
  where
    TyName spelled = inClass decl
    opening =
      "instance "
        <> T.unpack spelled
        <> " "
        <> printType home 1 (inType decl)
        <> case inContext decl of
          [] -> ""
          context -> " where " <> intercalate ", " [T.unpack c <> " " <> T.unpack v | (TyName c, TyVar v) <- context]
    shape flat
      | flat = opening <> " { " <> intercalate ", " (map (method True home) bindings) <> " }"
      | otherwise =
          opening
            <> " {\n"
            <> pad (home + 2)
            <> intercalate (",\n" <> pad (home + 2)) (map (method False (home + 2)) bindings)
            <> "\n"
            <> pad home
            <> "}"
    method flat col b =
      let (params, core) = (rbParams b, rbBody b)
          Identifier name = maybe (rbName b) snd (M.lookup (rbName b) (envInstances env))
       in header env (T.unpack name) (unwords (map (spell env) params)) Nothing flat col core

-- | @let rec f x y = e@, or a group joined by @and@, with the opening word
-- given, which may start with @export@. A recursive binding
-- always has at least one parameter.
--
-- @and@ starts a line of its own when the group does not fit, because a
-- reader looks for the name of each binding at the left.
recursiveBinding :: Env -> Bool -> Int -> String -> [RecBinding (Expr Span)] -> String
recursiveBinding env flat home word bindings = case bindings of
  [] -> ""
  (first : rest) ->
    one word first
      <> concatMap joined rest
  where
    -- A comment above an @and@ needs lines of its own, so a group that
    -- has one is never flat.
    joined b = case saidBefore env (andAt b) of
      [] | flat -> " " <> one "and" b
      said -> "\n" <> leadLines home said <> pad home <> one "and" b
    one opening b =
      let (params, core) = (rbParams b, rbBody b)
          names =
            unwords
              (spell env (rbName b) : map (spell env) params)
       in header env opening names (rbSignature b) flat home core

-- | @\<lead> \<names> = \<body>@, with the body on the next line when it is
-- long. @opening@ is @let@, @let rec@, or the @and@ that joins a group.
--
-- A signature goes after the names, because it says what the name being
-- bound has and not what the body answers with.
header :: Env -> String -> String -> Maybe Ty -> Bool -> Int -> Expr Span -> String
header env opening names said flat home core
  | flat = start <> expr env True home (home + length start) 0 core
  | otherwise = group home shape
  where
    written = maybe "" (\ty -> ": " <> printType (home + 2) 0 ty) said
    start = opening <> " " <> names <> written <> " = "
    shape inner
      | inner = start <> expr env True home (home + length start) 0 core
      | otherwise =
          opening
            <> " "
            <> names
            <> written
            <> " =\n"
            <> pad (home + 2)
            <> expr env False (home + 2) (home + 2) 0 core

-- | The parameters a lambda names, when none says its type, and what is
-- under them. A lambda inside it is a function it answers, not more
-- parameters.
lambdas :: Expr Span -> ([Identifier], Expr Span)
lambdas e = case exprBody e of
  Lambda params body | all (isNothing . snd) params -> (map fst params, body)
  _ -> ([], e)

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

-- | An expression at a home column, the column it starts at, and a
-- precedence.
--
-- The home column is where a broken form indents from. The start column is
-- only used to ask whether the flat form fits.
--
-- 0 takes anything, 1 a comparison, 2 @+ - ++@, 3 @*@, 4 an application and
-- 5 an atom. A construct that binds looser than the level it is asked for
-- gets brackets.
expr :: Env -> Bool -> Int -> Int -> Int -> Expr Span -> String
expr env flat home col level e = case exprBody e of
  Var held -> spell env held
  -- A negative number is only read where an expression starts, so as an
  -- argument it is in brackets: f (-1), and not f -1, which takes one away.
  Lit literal@(LInt n) | n < 0 -> wrap (level > 6) home (literalText literal)
  Lit literal@(LFloat x) | x < 0 || isNegativeZero x -> wrap (level > 6) home (literalText literal)
  Lit literal@(LInt64 n) | n < 0 -> wrap (level > 6) home (literalText literal)
  Lit literal -> literalText literal
  Field record (Label name) -> expr env flat home col 7 record <> "." <> T.unpack name
  -- A case that carries a unit writes its name alone, the way it is
  -- declared and the way an arm reads it.
  Variant (Label name) (Expr _ (Lit LUnit)) -> T.unpack name
  Variant (Label name) payload ->
    let opening = T.unpack name <> " "
     in wrap
          (level > 6)
          home
          (opening <> expr env flat home (indented col level opening) 7 payload)
  Perform _ (Operation operation) argument ->
    let opening = "perform " <> T.unpack operation <> " "
     in wrap
          (level > 6)
          home
          (opening <> expr env flat home (indented col level opening) 7 argument)
  App fn arguments ->
    let -- A call of what a call answers keeps its brackets: @(f x) y@.
        fnLevel = case exprBody fn of
          App {} -> 7
          _ -> 6
        shape inner
          | inner =
              let rendered = expr env True home col fnLevel fn
               in rendered
                    <> concatMap (\one -> " " <> expr env True home col 7 one) arguments
          | otherwise =
              if fits col (takeWhile (/= '\n') hugged) then hugged else eachOwnLine
        -- The last argument is where a record or a match usually is, so it
        -- keeps the line it started on and breaks inside itself.
        hugged =
          front <> " " <> expr env False home (after col front + 1) 7 (last arguments)
        front =
          expr env True home col fnLevel fn
            <> concatMap (\one -> " " <> expr env True home col 7 one) (init arguments)
        eachOwnLine =
          expr env False home col fnLevel fn
            <> concatMap
              ( \one ->
                  "\n"
                    <> pad (home + 2)
                    <> expr env False (home + 2) (home + 2) 7 one
              )
              arguments
     in wrap (level > 6) home (breakable flat col shape)
  Prim PArray values -> breakable flat col (arrayShape env flat home col values)
  -- @length s@, @take s n@ and @drop s n@ are written as a keyword and its
  -- atoms, so they print the way an application does. Every operand is an
  -- atom, so the flat form is the only one it needs.
  Prim op arguments
    | Nothing <- precedenceOf op ->
        wrap
          (level > 6)
          home
          ( keywordText op
              <> concatMap (\one -> " " <> expr env True home col 7 one) arguments
          )
  Prim op _ ->
    let here = fromMaybe 6 (precedenceOf op)
        (first, rest) = operands here e
        -- A comparison does not chain, so neither side may be one.
        leftLevel = if here == comparisonLevel then here + 1 else here
        shape inner
          | inner =
              let rendered = expr env True home col leftLevel first
               in rendered <> concatMap (flatly rendered) rest
          | otherwise =
              expr env False home col leftLevel first
                <> concatMap brokenly rest
        flatly rendered (nextOp, operand) =
          let opening = " " <> operatorText nextOp <> " "
           in opening
                <> expr
                  env
                  True
                  home
                  (after col rendered + length opening)
                  (here + 1)
                  operand
        brokenly (nextOp, operand) =
          let opening = operatorText nextOp <> " "
              at = home + 2
           in "\n"
                <> pad at
                <> opening
                <> expr env False at (at + length opening) (here + 1) operand
     in wrap (level > here) home (breakable flat col shape)
  Lambda params core ->
    let -- One parameter may say its type plainly; among several, one that
        -- says it is in brackets.
        arrows = case params of
          [(param, said)] -> "\\" <> spell env param <> maybe "" (\ty -> ": " <> printType col 1 ty) said <> " -> "
          _ -> "\\" <> unwords (map one params) <> " -> "
        one (param, said) = case said of
          Nothing -> spell env param
          Just ty -> "(" <> spell env param <> ": " <> printType col 0 ty <> ")"
     in wrap
          (level > 0)
          home
          (arrows <> expr env flat home (col + length arrows) 0 core)
  -- A binding is a block, and a block is only allowed inside brackets.
  Let {}
    | Just (subject, arms) <- asValueMatch env e ->
        wrap (level > 0) home (valueMatch env flat home subject arms)
    | otherwise -> bracketed env flat home col e
  LetRec {} -> bracketed env flat home col e
  Record fields -> breakable flat col (recordShape env flat home col (map fieldEntry fields))
  -- The spread goes first, whichever place it was written in: the fields
  -- written replace its own, and first is where that reads right.
  Spread base fields ->
    breakable flat col (recordShape env flat home col (("...", base) : map fieldEntry fields))
  -- @a && b@ and @a || b@ are an @if@ by the time this sees them, the way a
  -- match on a value is an @if@ chain.
  If {}
    | Just (text, here, left, right) <- asShortCircuit e ->
        let opening = " " <> text <> " "
            shape inner =
              let rendered = expr env inner home col here left
               in rendered
                    <> opening
                    <> expr
                      env
                      inner
                      home
                      (after col rendered + length opening)
                      (here + 1)
                      right
         in wrap (level > here) home (breakable flat col shape)
  If condition this that ->
    wrap
      (level > 0)
      home
      (breakable flat col (ifShape env flat home col condition this that))
  Match subject arms ->
    wrap
      (level > 0)
      home
      (breakable flat col (matchShape env home col subject (caseArms env arms)))
  Handle body handler ->
    wrap
      (level > 0)
      home
      (breakable flat col (handleShape env home col body handler))

-- | The @&&@ or @||@ an @if@ came from, as its text, its level and its two
-- operands.
--
-- @if a then b else false@ is @a && b@, and @if a then true else b@ is
-- @a || b@. A program that writes either @if@ by hand prints as the operator,
-- the same way one that writes an @if@ chain over @==@ prints as a match.
asShortCircuit :: Expr Span -> Maybe (String, Int, Expr Span, Expr Span)
asShortCircuit e = case exprBody e of
  If left this that -> case (exprBody this, exprBody that) of
    (Lit (LBool True), _) -> Just ("||", orLevel, left, that)
    (_, Lit (LBool False)) -> Just ("&&", andLevel, left, this)
    _ -> Nothing
  _ -> Nothing

-- | A run of operators that bind equally, as the first operand and the rest
-- with the operator that brought each one.
--
-- @a ++ b ++ c@ is one run, so it breaks as one and not as a staircase.
operands :: Int -> Expr Span -> (Expr Span, [(PrimOp, Expr Span)])
operands here e = case exprBody e of
  -- A comparison does not chain, so it is one step and never a run.
  Prim op [left, right]
    | precedenceOf op == Just here, here == comparisonLevel -> (left, [(op, right)])
    | precedenceOf op == Just here ->
        let (first, rest) = operands here left in (first, rest <> [(op, right)])
  _ -> (e, [])

-- | Where a child starts, given what is written before it and whether a
-- bracket goes in front.
indented :: Int -> Int -> String -> Int
indented col level opening = col + length opening + (if level > 6 then 1 else 0)

-- | Take the flat form when the caller asked for one, and otherwise when it
-- fits.
breakable :: Bool -> Int -> (Bool -> String) -> String
breakable flat col shape
  | flat = shape True
  | otherwise = group col shape

-- | @(let x = 1; x)@, or the same over several lines.
bracketed :: Env -> Bool -> Int -> Int -> Expr Span -> String
bracketed env flat home col e = breakable flat col shape
  where
    shape inner
      | inner = "(" <> block env True (col + 1) e <> ")"
      | otherwise =
          "(\n"
            <> pad (home + 2)
            <> block env False (home + 2) e
            <> "\n"
            <> pad home
            <> ")"

-- | A field as it is written: its name, then what it holds.
fieldEntry :: (Label, Expr Span) -> (String, Expr Span)
fieldEntry (Label name, held) = (T.unpack name <> ": ", held)

-- | What a record writes in front of each thing it holds: a field's name, or
-- the @...@ of a spread.
recordShape :: Env -> Bool -> Int -> Int -> [(String, Expr Span)] -> Bool -> String
recordShape _ _ _ _ [] _ = "{}"
recordShape env flat home col fields inner
  | inner = "{ " <> intercalate ", " (map (field True) fields) <> " }"
  | otherwise =
      "{\n"
        <> pad (home + 2)
        <> intercalate (",\n" <> pad (home + 2)) (map (field False) fields)
        <> "\n"
        <> pad home
        <> "}"
  where
    field one (opening, held) =
      let at = if one then col + 2 + length opening else home + 2
       in opening <> expr env (one || flat) at (at + length opening) 0 held

-- | @[1, 2, 3]@ on one line, or one value to a line the way a record breaks.
arrayShape :: Env -> Bool -> Int -> Int -> [Expr Span] -> Bool -> String
arrayShape _ _ _ _ [] _ = "[]"
arrayShape env flat home col values inner
  | inner = "[" <> intercalate ", " (map (expr env True home (col + 1) 0) values) <> "]"
  | otherwise =
      "[\n"
        <> pad (home + 2)
        <> intercalate (",\n" <> pad (home + 2)) (map (expr env flat (home + 2) (home + 2) 0) values)
        <> "\n"
        <> pad home
        <> "]"

ifShape :: Env -> Bool -> Int -> Int -> Expr Span -> Expr Span -> Expr Span -> Bool -> String
ifShape env flat home col condition this that inner
  | inner =
      "if "
        <> expr env True home (col + 3) 1 condition
        <> " then "
        <> expr env True home col thisLevel this
        <> if unit that then "" else " else " <> expr env True home col 0 that
  | otherwise =
      "if "
        <> expr env flat home (col + 3) 1 condition
        <> " then\n"
        <> pad (home + 2)
        <> expr env False (home + 2) (home + 2) thisLevel this
        <> rest
  where
    -- An else that gives () is left out, written or not: an if with none
    -- gives () already.
    unit e = case exprBody e of
      Lit LUnit -> True
      _ -> False
    -- An else goes with the nearest if that has none, so a then that ends
    -- in one goes in brackets when this if has an else of its own.
    thisLevel = if not (unit that) && endsOpen this then 1 else 0
    -- A chain of them reads as one thing, so it stays at one column.
    rest
      | unit that = ""
      | otherwise =
          "\n" <> pad home <> case exprBody that of
            If nextCondition nextThis nextThat ->
              "else "
                <> ifShape env flat home (home + 5) nextCondition nextThis nextThat False
            _ ->
              "else\n"
                <> pad (home + 2)
                <> expr env False (home + 2) (home + 2) 0 that

-- | Whether an expression ends in an if with no else, which an else written
-- after it would join.
endsOpen :: Expr Span -> Bool
endsOpen e = case exprBody e of
  If _ _ that -> case exprBody that of
    Lit LUnit -> True
    _ -> endsOpen that
  Lambda _ inner -> endsOpen inner
  _ -> False

matchShape :: Env -> Int -> Int -> Expr Span -> [(String, Expr Span)] -> Bool -> String
matchShape env home col subject arms inner =
  braced inner home start [armLine env inner home pattern body | (pattern, body) <- arms]
  where
    start
      | inner = flatStart
      | otherwise = group col opening
    flatStart = "match " <> expr env True home (col + 6) 0 subject <> " with"
    opening single
      | single = flatStart
      | otherwise =
          "match\n"
            <> pad (home + 2)
            <> expr env False (home + 2) (home + 2) 0 subject
            <> "\n"
            <> pad home
            <> "with"

-- | The arms of a match on a variant, with the pattern each one binds.
--
-- One case may have been written as several arms, the last of which takes
-- every value the case holds and the rest of which test one. They are one
-- 'Arm' by the time this sees them, so this takes the group apart again.
caseArms :: Env -> [Arm (Expr Span)] -> [(String, Expr Span)]
caseArms env arms =
  [ (T.unpack name <> pattern, body)
  | arm <- arms,
    let Label name = armCase arm,
    (pattern, body) <- fellThrough arm (ofCase (armBind arm) (armBody arm))
  ]
  where
    -- A case whose arms all test, in a match that ends in _, goes on to the
    -- body of the _. The parser put that body in as the case's last arm, and
    -- it is the same expression, spans and all, so it is not written out.
    fellThrough arm pieces = case (wildcardBody, reverse pieces) of
      (Just body, ("", last') : earlier@(_ : _))
        | armCase arm /= wildcardCase, last' == body -> reverse earlier
      _ -> pieces
    wildcardBody = case [armBody arm | arm <- arms, armCase arm == wildcardCase] of
      (body : _) -> Just body
      [] -> Nothing
    ofCase held body
      -- Where the last arm for a case tests, what it does not take is the
      -- loop 'Parser.never' makes, which no value reaches and nothing wrote.
      | isNever body = []
      -- A statement that carries a comment is not folded into the pattern.
      -- Folding it would drop what was written in front of it, and a name
      -- for the payload costs one word.
      | not (null (saidBefore env (offsetOf body))) = [plain held body]
      | Just (pattern, taken, rest) <- asCaseTestedArm env held body =
          (" " <> pattern, taken) : ofCase held rest
      | otherwise = case asTestedArm env held body of
          Just (pattern, taken, rest) -> (" " <> pattern, taken) : ofCase held rest
          Nothing -> [armPattern env held body]
    plain held body
      | occurs name body = (" " <> spell env held, body)
      | otherwise = ("", body)
      where
        Identifier name = held

-- | The loop the parser puts where a match's arms leave nothing.
isNever :: Expr Span -> Bool
isNever e = case exprBody e of
  LetRec [RecBinding (Identifier loop) Nothing _ _] _ -> "never" `T.isSuffixOf` loop && made loop
  _ -> False

-- | One arm of a case that tests, as its pattern, its body, and the arms
-- after it.
--
-- A testing arm binds every field of its pattern and then tests the names it
-- was given a literal for, so the bindings say which fields there were and in
-- what order, and the condition says which of them were written as a
-- literal. A payload that is a literal on its own binds nothing and tests the
-- name the case already has.
asTestedArm :: Env -> Identifier -> Expr Span -> Maybe (String, Expr Span, Expr Span)
asTestedArm env held body = do
  If condition taken rest <- Just (exprBody remainder)
  said <- literalsOf condition
  -- Only a name the pattern binds can be written as a literal in it. A test
  -- of anything else, such as a parameter of the function the match is in,
  -- stays an if: folding it in would drop the test.
  if M.keysSet said `S.isSubsetOf` patternNames held body then Just () else Nothing
  -- Nothing but the tests may read the payload itself, or the pattern would
  -- drop a name this arm still needs. The arms after it read it again, which
  -- is why only this arm's body is asked.
  if occurs name taken then Nothing else Just ()
  let inner = env {envNames = M.union said (envNames env)}
  case fst (fieldsOf inner held body) of
    -- A payload that is a literal on its own binds nothing, so the test
    -- reads the name the case already has.
    [] | Just literal <- M.lookup name said -> Just (literal, taken, rest)
    [] -> Nothing
    fields -> Just (fieldsText fields, taken, rest)
  where
    Identifier name = held
    remainder = snd (fieldsOf env held body)

-- | One arm of a case whose pattern holds a case, as its pattern, its body,
-- and the arms after it.
--
-- The parser makes the arms after it a function of a unit, binds the fields,
-- and then tries each part of the pattern in turn. Every way to fail calls
-- that function. See 'Parser.tryPattern'.
asCaseTestedArm :: Env -> Identifier -> Expr Span -> Maybe (String, Expr Span, Expr Span)
asCaseTestedArm env held body = do
  Let miss@(Identifier missName) Nothing thunk inner <- Just (exprBody body)
  Lambda [(_, Nothing)] rest <- Just (exprBody thunk)
  if made missName then Just () else Nothing
  (shape, taken) <- Just (readShape env miss held inner)
  -- What is left is the arm's own body, so nothing made up reads it.
  if occurs missName taken || occurs heldName taken then Nothing else Just ()
  case shape of
    ShapeFields _ -> Just (shapeText shape, taken, rest)
    ShapeCase {} -> Just (payloadText shape, taken, rest)
    _ -> Nothing
  where
    Identifier heldName = held

-- | A pattern read back from the tree 'Parser.tryPattern' makes.
data Shape
  = ShapeName String
  | ShapeLiteral String
  | ShapeFields [(String, Shape)]
  | -- | A case, what it holds, and whether its type declares it with no
    -- payload, so it needs no brackets after another case.
    ShapeCase String (Maybe Shape) Bool

-- | The pattern at a name, and the body it runs when it matches. Only a
-- made-up name is taken apart, because the parser names every part of a
-- pattern that tests something.
readShape :: Env -> Identifier -> Identifier -> Expr Span -> (Shape, Expr Span)
readShape env miss held e
  | not (made heldName) = (ShapeName (spell env held), e)
  | otherwise = case exprBody e of
      If condition success failure
        | Prim PEq [left, right] <- exprBody condition,
          Var found <- exprBody left,
          found == held,
          Lit literal <- exprBody right,
          missed failure ->
            (ShapeLiteral (literalText literal), success)
      Match subject [Arm (Label armCase) bound inside, Arm other _ failure]
        | Var found <- exprBody subject,
          found == held,
          other == wildcardCase,
          missed failure ->
            let (payload, success) = readShape env miss bound inside
                Identifier boundName = bound
                kept = case payload of
                  -- A made-up name nothing reads is a case with no payload.
                  ShapeName _ | made boundName -> Nothing
                  _ -> Just payload
             in (ShapeCase (T.unpack armCase) kept ("nullary" `T.isSuffixOf` boundName), success)
      _ -> case fieldLets e of
        ([], _) -> (ShapeName (spell env held), e)
        (fields, remaining) ->
          let step (done, at) (label, bound) =
                let (inner, next) = readShape env miss bound at
                 in (done <> [(label, inner)], next)
              (shapes, success) = foldl step ([], remaining) fields
           in (ShapeFields shapes, success)
  where
    Identifier heldName = held
    missed failure = case exprBody failure of
      App function [argument]
        | Var found <- exprBody function,
          found == miss,
          Lit LUnit <- exprBody argument ->
            True
      _ -> False
    -- The fields bound off this name, one after another.
    fieldLets at = case exprBody at of
      Let bound Nothing value inner
        | Just label <- fieldOf heldName value ->
            let (more, remaining) = fieldLets inner in ((label, bound) : more, remaining)
      _ -> ([], at)

-- | A pattern as the source writes it.
shapeText :: Shape -> String
shapeText = \case
  ShapeName spelled -> spelled
  ShapeLiteral spelled -> spelled
  ShapeFields fields -> fieldsText [field label inner | (label, inner) <- fields]
  ShapeCase name payload _ -> name <> maybe "" ((" " <>) . payloadText) payload
  where
    field label = \case
      ShapeName spelled | spelled == label -> label
      inner -> label <> ": " <> shapeText inner

-- | A pattern after a case name. A case there needs brackets, or it would be
-- read as one more argument, unless its type declares it with no payload.
payloadText :: Shape -> String
payloadText = \case
  ShapeCase name Nothing True -> name
  inner@(ShapeCase {}) -> "(" <> shapeText inner <> ")"
  inner -> shapeText inner

-- | The name each test compares to a literal, and the literal it wrote.
--
-- Every test is a name against a literal, and they are joined the way @&&@
-- joins them. Anything else is not a pattern that tests.
literalsOf :: Expr Span -> Maybe (M.Map Text String)
literalsOf e = case exprBody e of
  Prim PEq [left, right]
    | Var (Identifier name) <- exprBody left,
      Lit literal <- exprBody right ->
        Just (M.singleton name (literalText literal))
  If first rest (Expr _ (Lit (LBool False))) ->
    M.union <$> literalsOf first <*> literalsOf rest
  _ -> Nothing

valueMatch :: Env -> Bool -> Int -> Expr Span -> [(String, Expr Span)] -> String
valueMatch env flat home subject arms =
  breakable flat home (matchShape env home home subject arms)

handleShape :: Env -> Int -> Int -> Expr Span -> Handler (Expr Span) -> Bool -> String
handleShape env home col body handler inner =
  braced inner home start (returns <> map clause (hClauses handler))
  where
    Effect effectName = hEffect handler
    -- A handler that holds a value says so after its effect.
    name =
      T.unpack effectName <> case hState handler of
        Just (held, initial) -> "(" <> spell env held <> " = " <> expr env True home home 0 initial <> ")"
        Nothing -> ""
    -- The body of a handle is often the whole program, so it may take lines
    -- of its own. The clauses stay where they were.
    start
      | inner = flatStart
      | otherwise = group col opening
    flatStart = "handle " <> expr env True home (col + 7) 1 body <> " with " <> name
    opening single
      | single = flatStart
      | otherwise =
          "handle\n"
            <> pad (home + 2)
            <> expr env False (home + 2) (home + 2) 1 body
            <> "\n"
            <> pad home
            <> "with "
            <> name
    returns =
      [ armLine env inner home ("return " <> spell env held) clauseBody
      | (held, clauseBody) <- toList (hReturn handler)
      ]
    clause c =
      let Operation operation = cOperation c
       in armLine
            env
            inner
            home
            (unwords [T.unpack operation, spell env (cParam c), spell env (cContinuation c)])
            (cBody c)

-- | @Ok x -> body@. The body is a block, so it needs no brackets.
armLine :: Env -> Bool -> Int -> String -> Expr Span -> String
armLine env inner home pattern body
  | inner = pattern <> " -> " <> block env True (home + 2) body
  | otherwise = group (home + 2) shape
  where
    shape one
      | one = pattern <> " -> " <> block env True (home + 2 + length pattern + 4) body
      | otherwise =
          pattern <> " ->\n" <> pad (home + 4) <> block env False (home + 4) body

-- | @\<start> { a, b }@, or the arms one to a line.
braced :: Bool -> Int -> String -> [String] -> String
braced inner home start parts
  | inner = start <> " { " <> intercalate ", " parts <> " }"
  | otherwise =
      start
        <> " {\n"
        <> pad (home + 2)
        <> intercalate (",\n" <> pad (home + 2)) parts
        <> "\n"
        <> pad home
        <> "}"

-------------------------------------------------------------------------------
-- what the parser desugared
-------------------------------------------------------------------------------

-- | An arm's pattern, and what is left of its body.
--
-- @Add p -> let left = p.left; let right = p.right; e@ is
-- @Add { left, right } -> e@, and an arm nothing reads the payload of needs
-- no pattern at all. The shape is what says so, not the name, so a match
-- written the long way comes out the short way.
armPattern :: Env -> Identifier -> Expr Span -> (String, Expr Span)
armPattern env held body = case renamed of
  Just (spelled, rest) -> (" " <> spelled, rest)
  Nothing -> case fieldPattern env held body of
    Just (pattern, rest) -> (" " <> pattern, rest)
    Nothing
      | not (occurs name body) -> ("", body)
      | otherwise -> (" " <> spell env held, body)
  where
    Identifier name = held
    -- A case written as several arms gives them one name to share, so an arm
    -- that named the payload itself binds its own name to that one.
    renamed = case exprBody body of
      Let bound Nothing value rest
        | Var found <- exprBody value,
          found == held,
          not (occurs name rest) ->
            Just (spell env bound, rest)
      _ -> Nothing

-- | @{ head, tail }@, from the field reads it turns into.
--
-- Nothing after the fields may read the record itself, or the pattern would
-- drop a name the body still needs.
fieldPattern :: Env -> Identifier -> Expr Span -> Maybe (String, Expr Span)
fieldPattern env held body
  | null fields = Nothing
  | occurs name rest = Nothing
  | otherwise = Just (fieldsText fields, rest)
  where
    Identifier name = held
    (fields, rest) = fieldsOf env held body

-- | @{ head, tail }@, from a list of fields.
fieldsText :: [String] -> String
fieldsText fields = "{ " <> intercalate ", " fields <> " }"

-- | The fields a chain of bindings reads off one record, and what is left
-- after the last of them.
--
-- Nothing here says whether the pattern is allowed: 'fieldPattern' asks
-- whether anything after it still reads the record, and an arm that tests
-- asks the same of its own body alone.
fieldsOf :: Env -> Identifier -> Expr Span -> ([String], Expr Span)
fieldsOf env (Identifier name) = run
  where
    run e = case exprBody e of
      Let bound Nothing value inner
        | Just label <- fieldOf name value ->
            case fieldPattern env bound inner of
              -- The field is a record the arm takes apart again.
              Just (nested, left) ->
                let (more, final) = run left in ((label <> ": " <> nested) : more, final)
              Nothing ->
                let (more, final) = run inner
                    spelled = spell env bound
                    entry
                      | spelled == label = label
                      | otherwise = label <> ": " <> spelled
                 in (entry : more, final)
      _ -> ([], e)

-- | The names an arm's pattern binds: the payload's own, and every field's,
-- however deep the pattern takes the record apart.
patternNames :: Identifier -> Expr Span -> S.Set Text
patternNames (Identifier name) = go (S.singleton name)
  where
    go bound e = case exprBody e of
      Let (Identifier held) Nothing value inner
        | Field record _ <- exprBody value,
          Var (Identifier from) <- exprBody record,
          from `S.member` bound ->
            go (S.insert held bound) inner
      _ -> bound

-- | The label, when this expression reads a field of that record.
fieldOf :: Text -> Expr Span -> Maybe String
fieldOf name value = case exprBody value of
  Field record (Label label)
    | Var (Identifier held) <- exprBody record, held == name -> Just (T.unpack label)
  _ -> Nothing

-- | A match on a value, from the @if@ chain the parser turns one into.
--
-- @let s = e; if s == 0 then a else b@ is @match e with { 0 -> a, _ -> b }@.
-- Nothing but the tests may read the name, because the match does not bind
-- one.
asValueMatch :: Env -> Expr Span -> Maybe (Expr Span, [(String, Expr Span)])
asValueMatch env e = case exprBody e of
  Let (Identifier name) Nothing subject rest
    | not (null tests),
      not (any (occurs name . snd) tests),
      Just final <- lastArm name tests remaining ->
        Just (subject, tests <> [final])
    where
      (tests, remaining) = chain name rest
  _ -> Nothing
  where
    chain name held = case exprBody held of
      If condition body rest
        | Just literal <- comparedWith name condition ->
            let (more, final) = chain name rest
             in ((literalText literal, body) : more, final)
      _ -> ([], held)

    lastArm name tests remaining = case exprBody remaining of
      -- @other -> body@, which is how the parser binds what is left.
      Let bound Nothing value body
        | Var (Identifier held) <- exprBody value,
          held == name,
          not (occurs name body) ->
            Just (spell env bound, body)
      _
        | occurs name remaining -> Nothing
        -- true and false are every bool, so that pair needs no last arm.
        | [(one, _)] <- tests, Just other <- otherBool one -> Just (other, remaining)
        | otherwise -> Just ("_", remaining)

    comparedWith name condition = case exprBody condition of
      Prim PEq [left, right]
        | Var (Identifier held) <- exprBody left,
          held == name,
          Lit literal <- exprBody right ->
            Just literal
      _ -> Nothing

    otherBool "true" = Just "false"
    otherBool "false" = Just "true"
    otherBool _ = Nothing

-------------------------------------------------------------------------------
-- words and operators
-------------------------------------------------------------------------------

-- | Where an operator binds. 'Nothing' is one that is written as a keyword
-- and its atoms, which binds like an application instead.
-- | @||@ binds loosest of the operators, then @&&@, then a comparison.
--
-- These two are not operators by the time this sees them: each one is an
-- @if@, because it has to stop at the first operand when that settles the
-- answer. 'asShortCircuit' reads one back.
orLevel :: Int
orLevel = 1

andLevel :: Int
andLevel = 2

comparisonLevel :: Int
comparisonLevel = 3

precedenceOf :: PrimOp -> Maybe Int
precedenceOf = \case
  PEq -> Just 3
  PNotEq -> Just 3
  PLess -> Just 3
  PGreater -> Just 3
  PLessEq -> Just 3
  PGreaterEq -> Just 3
  PAdd -> Just 4
  PSub -> Just 4
  PConcat -> Just 4
  PMul -> Just 5
  PDiv -> Just 5
  PMod -> Just 5
  PNot -> Nothing
  PToFloat -> Nothing
  PTruncate -> Nothing
  PParseFloat -> Nothing
  PShowFloat -> Nothing
  PToInt64 -> Nothing
  PWrapInt -> Nothing
  PParseInt64 -> Nothing
  PShowInt64 -> Nothing
  PTruncate64 -> Nothing
  PLength -> Nothing
  PTake -> Nothing
  PDrop -> Nothing
  -- An array is written in brackets, and the rest are functions the parser
  -- never makes a node for.
  PArray -> Nothing
  PSize -> Nothing
  PGet -> Nothing
  PSet -> Nothing
  PPush -> Nothing
  PSlice -> Nothing
  PAppend -> Nothing
  PRepeat -> Nothing
  PToInt -> Nothing
  PCharAt -> Nothing
  PCode -> Nothing
  PFromCode -> Nothing
  PShowChar -> Nothing

-- | The keyword a prefix operator is written with.
keywordText :: PrimOp -> String
keywordText = \case
  PNot -> "not"
  PLength -> "length"
  PTake -> "take"
  PDrop -> "drop"
  other -> operatorText other

operatorText :: PrimOp -> String
operatorText = \case
  PEq -> "=="
  PNotEq -> "!="
  PLess -> "<"
  PGreater -> ">"
  PLessEq -> "<="
  PGreaterEq -> ">="
  PAdd -> "+"
  PSub -> "-"
  PConcat -> "++"
  PMul -> "*"
  PDiv -> "/"
  PMod -> "%"
  PNot -> "not"
  PLength -> "length"
  PTake -> "take"
  PDrop -> "drop"
  other -> maybe "" (\(Identifier name) -> T.unpack name) (lookup other [(op, n) | (n, op) <- M.toList builtinFunctions])

literalText :: Lit -> String
literalText = \case
  LInt n -> show n
  LBool True -> "true"
  LBool False -> "false"
  LUnit -> "()"
  LString text -> "\"" <> escapeString (T.unpack text) <> "\""
  LChar c -> charLiteral c
  LFloat x -> floatSource x
  LInt64 n -> show n

-------------------------------------------------------------------------------
-- comments
-------------------------------------------------------------------------------

-- | Every comment in the source, and the offset it starts at.
--
-- The lexer throws these away, so they are found again here. A @--@ inside
-- a string is not one, which is the only reason this has to scan at all.
comments :: Text -> [(Int, String)]
comments source = go 0 ' ' (T.unpack source)
  where
    -- prev is the character before, which says whether a ' is in a name.
    go _ _ [] = []
    go at _ ('"' : rest) = let (used, left) = string 1 rest in go (at + used) ' ' left
    -- A ' after a name's character is part of the name, as in x'. Any
    -- other ' starts a character literal, such as '"' or '-', which must
    -- not start a string or a comment.
    go at prev ('\'' : rest)
      | not (nameChar prev) = let (used, left) = character 1 rest in go (at + used) ' ' left
    go at _ ('-' : '-' : rest) =
      let (text, left) = break (== '\n') rest
       in (at, "--" <> text) : go (at + 2 + length text) ' ' left
    go at _ ('{' : '-' : rest) =
      let (text, left) = untilClose rest
       in (at, "{-" <> text) : go (at + 2 + length text) ' ' left
    go at _ (c : rest) = go (at + 1) c rest

    -- The same characters as a name's tail in the parser.
    nameChar c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9']) || c == '_' || c == '\''

    -- A string, counted to its closing quote so the offsets stay right.
    string used ('\\' : _ : rest) = string (used + 2) rest
    string used ('"' : rest) = (used + 1, rest)
    string used (_ : rest) = string (used + 1) rest
    string used [] = (used, [])

    -- A character literal, from after its opening quote to after its
    -- closing one. An escape such as '\'' or '\u{22}' goes to the next '.
    character used ('\\' : _ : rest) = closing (used + 2) rest
    character used (_ : rest) = closing (used + 1) rest
    character used [] = (used, [])
    closing used ('\'' : rest) = (used + 1, rest)
    closing used (_ : rest) = closing (used + 1) rest
    closing used [] = (used, [])

    untilClose ('-' : '}' : rest) = ("-}", rest)
    untilClose (c : rest) =
      let (text, left) = untilClose rest in (c : text, left)
    untilClose [] = ([], [])

-- | Give every comment to the first declaration or statement after it.
--
-- A blank line in front of a comment, or in front of the thing itself, is
-- kept as a blank line. Nothing else about the old layout survives.
attach :: Text -> [(Int, String)] -> [Int] -> (M.Map Int [String], [(Int, String)])
attach source said offsets = (M.fromList entries, orphans)
  where
    stopSet = S.fromList offsets
    owner at = S.lookupGT at stopSet
    -- Each comment's statement, found once, with the comments in the order
    -- they were written.
    owned = M.fromListWith (flip (<>)) [(stop, [one]) | one <- said, Just stop <- [owner (fst one)]]
    orphans = [one | one <- said, Nothing <- [owner (fst one)]]
    blanks = blankStarts source
    entries =
      [ (stop, before)
      | stop <- S.toAscList stopSet,
        let mine = M.findWithDefault [] stop owned,
        -- A blank line belongs to the first thing that gets printed after
        -- it: each comment, test or declaration in front of the statement
        -- keeps its own, and with none the statement does.
        let before = case mine of
              [] -> ["" | S.member stop blanks]
              _ -> concat [["" | S.member at blanks] <> [text] | (at, text) <- mine] <> ["" | S.member stop blanks],
        not (null before)
      ]

-- | Every offset the source has a blank line right before: the whitespace
-- that ends there holds more than one newline.
--
-- A statement written with @export@ starts after the word, so the blank
-- line before the word is before the statement too.
--
-- One walk over the whole source. Asking at each offset meant taking the
-- source up to it, every time, which grew with the square of the file.
blankStarts :: Text -> S.Set Int
blankStarts source = S.fromList (go 0 0 (T.unpack source))
  where
    go at newlines rest =
      (if at > 0 && newlines > (1 :: Int) then at : afterExport at rest else []) <> case rest of
        [] -> []
        c : more
          | c == '\n' -> go (at + 1) (newlines + 1) more
          | isSpace c -> go (at + 1) newlines more
          | otherwise -> go (at + 1) 0 more
    afterExport at rest = case splitAt 6 rest of
      ("export", gap@(c : _))
        | isSpace c -> [at + 6 + length (takeWhile isSpace gap)]
      _ -> []

-- | Where a comment may go: in front of a declaration, or in front of a
-- statement of any block.
stops :: Program Span -> [Int]
stops program =
  map (spanStart . idSpan) (pImports program)
    -- A type or an effect written after the block started is printed the
    -- way a test is, in front of the statement after it, so it is not a
    -- place of its own.
    <> filter (<= blockStart) (map (spanStart . tdSpan) (pTypes program))
    <> filter (<= blockStart) (map (spanStart . edSpan) (pDecls program))
    <> filter (<= blockStart) (map (spanStart . cdSpan) (pClasses program))
    <> blockStops (pBody program)
  where
    blockStart = spanStart (exprAnn (pBody program))

blockStops :: Expr Span -> [Int]
blockStops e
  | libraryEnd e = []
  -- An instance's dictionary was not written, so nothing written is in
  -- front of it. Only the parser makes a name with an @\@@.
  | Let (Identifier held) _ _ next <- exprBody e, "dict@" `T.isPrefixOf` held = blockStops next
  | otherwise = spanStart (exprAnn e) : rest
  where
    rest = case exprBody e of
      Let _ _ bound body -> exprStops bound <> blockStops body
      LetRec bindings body -> andStops bindings <> concatMap (exprStops . rbBody) bindings <> blockStops body
      _ -> innerStops e

-- | Where the comments above each @and@ of a recursive group go: just in
-- front of the binding's body, so that they are not given to a statement
-- inside it. 'recursiveBinding' prints them above the @and@. An
-- instance's methods are a group too, but no @and@ joins them; only the
-- parser makes a name with an @\@@.
andStops :: [RecBinding (Expr Span)] -> [Int]
andStops bindings = [andAt b | b <- drop 1 bindings, let Identifier name = rbName b, not ("@" `T.isInfixOf` name)]

andAt :: RecBinding (Expr Span) -> Int
andAt b = spanStart (exprAnn (rbBody b)) - 1

exprStops :: Expr Span -> [Int]
exprStops e = case exprBody e of
  Let {} -> blockStops e
  LetRec {} -> blockStops e
  _ -> innerStops e

-- | The blocks inside an expression are an arm body, a clause body, and
-- whatever brackets hold. Everything else is an expression again.
innerStops :: Expr Span -> [Int]
innerStops e = case exprBody e of
  Match subject arms ->
    exprStops subject <> concatMap (blockStops . armBody) arms
  Handle body handler ->
    exprStops body
      <> concatMap (exprStops . snd) (toList (hState handler))
      <> concatMap (blockStops . snd) (toList (hReturn handler))
      <> concatMap (blockStops . cBody) (hClauses handler)
  other -> concatMap exprStops (toList other)

-------------------------------------------------------------------------------
-- names the parser made up
-------------------------------------------------------------------------------

-- | What to call every name the parser invented.
--
-- A made-up name starts with @$@, which no source can spell, so printing one
-- would give text that does not parse. A binder nothing reads needs no name
-- at all. The rest take the first free name of @p@, @p1@, @p2@ and so on.
--
-- Most of them are gone before this matters: a record pattern and a match on
-- a value both put their made-up name back where it came from.
nameTable :: Expr a -> M.Map Text String
nameTable e = M.fromList (zip wanted (map T.unpack (fresh (S.union taken (S.fromList wanted)))))
  where
    taken = namesOf e
    wanted = [name | name <- S.toList (S.filter made (namesOf e)), occurs name e]
    fresh used = take (length wanted) [name | name <- supply, not (S.member name used)]
    supply = "p" : ["p" <> T.pack (show (n :: Int)) | n <- [1 ..]]

-- | Every name the tree mentions, bound or read.
namesOf :: Expr a -> S.Set Text
namesOf e = here <> foldMap namesOf (toList (exprBody e))
  where
    here = case exprBody e of
      Var (Identifier name) -> S.singleton name
      Lambda params _ -> S.fromList [param | (Identifier param, _) <- params]
      Let (Identifier held) _ _ _ -> S.singleton held
      LetRec bindings _ ->
        S.fromList
          ( concat
              [ self : [param | Identifier param <- params]
              | RecBinding
                  { rbName = Identifier self,
                    rbParams = params
                  } <-
                  bindings
              ]
          )
      Match _ arms -> S.fromList [name | Arm {armBind = Identifier name} <- arms]
      Handle _ handler ->
        S.fromList
          ( [name | (Identifier name, _) <- toList (hReturn handler)]
              <> [name | (Identifier name, _) <- toList (hState handler)]
              <> concat
                [ [param, continuation]
                | Clause
                    { cParam = Identifier param,
                      cContinuation = Identifier continuation
                    } <-
                    hClauses handler
                ]
          )
      _ -> mempty

-- | Whether anything reads this name. Shadowing is ignored, which can only
-- keep a binder that could have gone.
occurs :: Text -> Expr a -> Bool
occurs wanted e = case exprBody e of
  Var (Identifier name) -> name == wanted
  _ -> any (occurs wanted) (toList (exprBody e))

-------------------------------------------------------------------------------
-- layout
-------------------------------------------------------------------------------

-- | Render flat, and take that when it fits on the line.
group :: Int -> (Bool -> String) -> String
group col shape
  | fits col flat = flat
  | otherwise = shape False
  where
    flat = shape True

-- | The column the text after this one starts at. A broken form ends
-- wherever its last line does, and the column before it no longer counts.
after :: Int -> String -> Int
after col text = case reverse (lines text) of
  (final : _ : _) -> length final
  _ -> col + length text

fits :: Int -> String -> Bool
fits col text = '\n' `notElem` text && col + length text <= width

pad :: Int -> String
pad n = replicate n ' '

-- | Brackets around a type, which never breaks over lines.
wrapType :: Bool -> String -> String
wrapType True text = "(" <> text <> ")"
wrapType False text = text

-- | Brackets.
--
-- A body that broke over lines goes on lines of its own, rather than hanging
-- off the bracket at whatever column that landed on. Its own indentation is
-- all measured from the home column, so moving it in by two moves every line
-- of it by two.
wrap :: Bool -> Int -> String -> String
wrap False _ text = text
wrap True home text
  | '\n' `notElem` text = "(" <> text <> ")"
  | otherwise =
      "(\n" <> pad (home + 2) <> shift text <> "\n" <> pad home <> ")"
  where
    shift = intercalate ("\n" <> pad 2) . lines
