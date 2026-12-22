{-# LANGUAGE OverloadedStrings #-}

-- | Every error in one file, for an editor that shows them all at once.
--
-- The compiler stops at its first error, which is right for a build. An
-- editor needs the rest too, so one syntax error does not hide every type
-- error after it.
--
-- __A syntax error skips its statement.__ The file is linked; when that
-- fails on a syntax error in this file, the error is kept, the statement it
-- is in is replaced with spaces, and the file is linked again. A statement
-- is everything from one line that starts with @let@, @type@, @effect@,
-- @test@, @property@, @bench@, @import@ or @export@ to the next. Spaces keep every offset after
-- it where it was, so the errors still point at the file the editor has.
--
-- __A type error does not stop the others.__ See
-- 'Compiler.Typecheck.typecheckEveryUnit': a unit that fails gives its
-- names a type that agrees with anything, so its uses report nothing.
--
-- A skipped statement's name is not in scope after it, and every use of it
-- would say so. Those are left out: the syntax error is the one to fix.
module Compiler.Diagnose
  ( Diagnostic (..),
    Analysis (..),
    analyse,
    analyseKept,
    diagnose,
    typeAt,
    hoverAt,
    statementStarts,
    definitionAt,
  )
where

import Compiler.Load (Files, Linked (..), LoadError (..), Visit, importMessage, importPath, importSpan, linkWrittenKept, parseFile, renderLoadError, tidy)
import Compiler.Print (declaredField, effectSignature, printType, typeDecl)
import Compiler.Test (prepareEachTest, testErrorMessage, testErrorSpan)
import Compiler.Typecheck (TypeCache, TypedUnit (..), renderSchemeWith, renderTypeAlone, typeErrorMessage, typeErrorSpan, typecheckEveryUnitWith)
import Compiler.Typecheck.Types (Scheme (..), Type (..), TypeError (..), Typed (..))
import Compiler.Types (Arm (..), ClassDecl (..), Clause (..), Effect (..), EffectDecl (..), Expr (..), ExprF (..), Handler (..), Identifier (..), ImportDecl (..), ImportItem (..), ImportKind (..), Label (..), MethodSig (..), OpSig (..), Operation (..), Program (..), RecBinding (..), Span (..), TestDecl (..), Ty (..), TyName (..), TyVar (..), TypeDecl (..), TypeDocs (..), constructors, docLines, importedAs, memberDoc)
import Compiler.Warn (Warning (..), warnings)
import Data.Char (isAlphaNum, isUpper)
import Data.Foldable (toList)
import Data.List (nub, sortOn)
import Data.Map qualified as M
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Parser (ParseError (..), parseImports, resolveMessage, resolveSpan)

-- | Where what is at an offset of a file is defined.
--
-- On an import: the file its path names, at its start, or the declaration
-- of a name it brings, in the file it comes from.
--
-- On a name the code uses: where it is bound. That is the name in its
-- @let@ or @let rec@, a parameter, what an arm of a match or a clause of a
-- handler binds, a method in a class the file declares, or, for a name an
-- import brings, its declaration in the file it comes from. The scope is
-- the parser's tree, so a name a closer binding shadows goes to that one.
--
-- Nothing when the offset is on none of these, or the file is not there.
--
-- A name the imported file imports from another, and passes on, is not
-- declared there, so it goes to the start of that file.
definitionAt :: Files -> FilePath -> Int -> Maybe (FilePath, Int)
definitionAt files path offset = do
  source <- M.lookup (tidy path) files
  imports <- either (const Nothing) Just (parseImports source)
  case [(decl, item) | decl <- imports, item <- onItem decl] of
    ((decl, item) : _) -> toItem decl item
    [] -> case [decl | decl <- imports, inside (idPathSpan decl)] of
      (decl : _) -> do
        let target = importPath (tidy path) (idPath decl)
        _ <- M.lookup target files
        pure (target, 0)
      [] -> do
        program <- parsedAround files path
        w <- wordAt source offset
        case useIn source offset w program of
          Just (Bound at) -> pure (tidy path, at)
          Just (Free n) -> case [(decl, item) | decl <- imports, item <- idItems decl, importedAs item == n] of
            ((decl, item) : _) -> toItem decl item
            [] -> listToMaybe [(tidy path, spanStart (msSpan m)) | c <- pClasses program, cdFile c == Nothing, m <- cdMethods c, msName m == Identifier n]
          Nothing -> Nothing
  where
    inside (Span from to) = offset >= from && offset < to
    onItem decl = [item | item <- idItems decl, inside (iiSpan item)]
    toItem decl item = do
      let target = importPath (tidy path) (idPath decl)
      _ <- M.lookup target files
      pure (target, maybe 0 (declaredIn item) (either (const Nothing) Just (parseFile files target)))
    declaredIn item program =
      let wanted = iiName item
          types =
            [(KindType, spanStart (tdSpan d)) | d <- pTypes program, unTyName (tdName d) == wanted]
              <> [(KindType, spanStart (cdSpan c)) | c <- pClasses program, unTyName (cdName c) == wanted]
          cases = [(KindType, spanStart (tdSpan d)) | d <- pTypes program, (Label c, _) <- constructors d, c == wanted]
          effects = [(KindEffect, spanStart (edSpan d)) | d <- pDecls program, let Effect e = edName d, e == wanted]
          operations = [(KindOperation, spanStart (opSpan o)) | d <- pDecls program, o <- edOps d, let Operation n = opName o, n == wanted]
          values = [(KindValue, at) | (Identifier n, at) <- bindings (pBody program), n == wanted]
          every = types <> cases <> effects <> operations <> values
       in case iiKind item of
            Just kind -> fromMaybe 0 (lookup kind every)
            Nothing -> maybe 0 snd (listToMaybe every)
    -- The names a file's block binds, where each binding starts. The last
    -- binding of a name is the one an import gets.
    bindings (Expr at body) = case body of
      Let n _ _ rest -> bindings rest <> [(n, spanStart at)]
      LetRec group rest -> bindings rest <> [(rbName b, spanStart at) | b <- group]
      _ -> []

-- | A file's tree, with each statement that does not parse, or each import
-- that does not load, replaced by spaces, the way 'analyseKept' does, so an
-- edit in progress elsewhere does not stop a jump.
parsedAround :: Files -> FilePath -> Maybe (Program Span)
parsedAround files path = go skipLimit (M.findWithDefault T.empty entry files)
  where
    entry = tidy path
    go left current = case parseFile (M.insert entry current files) entry of
      Right program -> Just program
      Left err
        | left > 0,
          Just current' <- without current err,
          current' /= current ->
            go (left - 1 :: Int) current'
      Left _ -> Nothing
    without current = \case
      EntryFailed (Syntax at _ _) -> fst <$> skip current (spanStart at)
      EntryFailed (Resolve err) -> fst <$> skip current (spanStart (resolveSpan err))
      -- Only the import: 'skip' takes everything up to the next line that
      -- starts a statement, which may be more than the import.
      ImportFailed _ _ err -> do
        imports <- either (const Nothing) Just (parseImports current)
        Span from to <- listToMaybe [idSpan d | d <- imports, let Span a b = idSpan d, a <= spanStart (importSpan err), spanStart (importSpan err) < b]
        let (before, rest) = T.splitAt from current
            (statement, after) = T.splitAt (to - from) rest
        pure (before <> T.map (\c -> if c == '\n' then c else ' ') statement <> after)
      _ -> Nothing

-- | What a name under the cursor is: bound in the file, where its binding
-- writes it, or bound nowhere in it.
data Use = Bound Int | Free Text

-- | The use of a name at an offset, in the block of a program or one of its
-- tests, and what binds it. A test sees every binding of the block.
--
-- The tree says where a binding starts and not where it writes its name,
-- so the name is the first word that is it from there: a @let@'s after the
-- keyword, a parameter's in the head of its @let@, an arm's after its case,
-- a clause's after its operation. A parameter the parser turned into a
-- lambda has its body's span, so its head is the binding around it.
useIn :: Text -> Int -> Text -> Program Span -> Maybe Use
useIn text offset w program =
  firstOf (go M.empty 0 (pBody program) : [go top 0 (testBody t) | t <- pTests program])
  where
    top = M.fromList (topLevel (pBody program))
    topLevel (Expr at body) = case body of
      Let (Identifier n) _ _ rest -> (n, nameAfter (spanStart at) n) : topLevel rest
      LetRec group rest -> [(n, nameAfter (spanStart at) n) | RecBinding {rbName = Identifier n} <- group] <> topLevel rest
      _ -> []
    firstOf = listToMaybe . concatMap toList
    go scope headAt (Expr at body) = case body of
      Var (Identifier n)
        | covers at, written n == w -> Just (maybe (Free (written n)) Bound (M.lookup n scope))
        | otherwise -> Nothing
      Lambda params inner ->
        let from = if spanStart at == spanStart (exprAnn inner) then headAt else spanStart at
            scope' = foldl (\acc (Identifier x, _) -> M.insert x (nameAfter from x) acc) scope params
         in go scope' headAt inner
      Let (Identifier n) _ value rest ->
        firstOf [go scope (spanStart at) value, go (M.insert n (nameAfter (spanStart at) n) scope) headAt rest]
      LetRec group rest ->
        let named = [(b, nameAfter (spanStart at) n) | b@RecBinding {rbName = Identifier n} <- group]
            scope' = M.union (M.fromList [(n, there) | (RecBinding {rbName = Identifier n}, there) <- named]) scope
         in firstOf $
              [ go (foldl (\acc (Identifier p) -> M.insert p (nameAfter there p) acc) scope' (rbParams b)) there (rbBody b)
              | (b, there) <- named
              ]
                <> [go scope' headAt rest]
      Match scrutinee arms ->
        firstOf $
          go scope headAt scrutinee
            : [ go (M.insert x (nameAfter (after (spanStart at) c) x) scope) headAt (armBody arm)
              | arm <- arms,
                let Label c = armCase arm
                    Identifier x = armBind arm
              ]
      Handle inner handler ->
        let from = spanStart at
            state = [(n, e) | Just (Identifier n, e) <- [hState handler]]
            held = M.fromList [(n, nameAfter from n) | (n, _) <- state]
            withHeld = M.union held scope
         in firstOf $
              [go scope headAt inner]
                <> [go scope headAt e | (_, e) <- state]
                <> [go (M.insert n (nameAfter from n) withHeld) headAt e | Just (Identifier n, e) <- [hReturn handler]]
                <> [ go (M.insert k (nameAfter (p' + T.length p) k) (M.insert p p' withHeld)) headAt (cBody clause)
                   | clause <- hClauses handler,
                     let Operation o = cOperation clause
                         Identifier p = cParam clause
                         Identifier k = cContinuation clause
                         p' = nameAfter (after from o) p
                   ]
      other -> firstOf (map (go scope headAt) (toList other))
    covers (Span from to) = from <= offset && offset <= max from to
    -- Just past the first word that is this one, from an offset.
    after from x = nameAfter from x + T.length x
    nameAfter from x = case [from + at | (at, y) <- wordsAt (T.drop from text), y == x] of
      (found : _) -> found
      [] -> from

-- | One error: where it is in the file, in characters from its start, and
-- what it says.
data Diagnostic = Diagnostic
  { diagSpan :: Span,
    diagMessage :: String
  }
  deriving (Eq, Show)

-- | Every span of the file a build starts from is below this, and every
-- span of a library above it.
ownSpans :: Int
ownSpans = 2 ^ (32 :: Int)

-- | The type of what is at this offset: the smallest typed node that covers
-- it. In the head of a binding, before its first node, it is the scheme of
-- each name the binding gives: @double: int -> int@.
--
-- In a type or an effect the file declares, it is the declaration.
--
-- A case, wherever it is written, says what building it takes and gives:
-- an arm of a match has no node of its own, so this is read from the word
-- under the cursor. So is a type's name in a signature, or inside another
-- declaration, which is that type's declaration.
typeAt :: Analysis -> Int -> Maybe String
typeAt analysis offset
  | Just w <- word, startsUpper w, Just shown <- M.lookup w (analysisCases analysis) = Just shown
  | otherwise = case [(width at, typedType t) | (at, t) <- nodes, covers at] of
      []
        | ((at, declaration) : _) <- [d | d@(at, _) <- analysisDeclarations analysis, covers at] ->
            case word of
              Just w | not (declares at w), Just named' <- M.lookup w (analysisTypes analysis) -> Just named'
              _ -> Just declaration
        | otherwise -> header
      found -> Just (render (snd (minimumOn fst found)))
  where
    word = wordAt (analysisText analysis) offset
    startsUpper w = maybe False (isUpper . fst) (T.uncons w)
    -- The declared name of a declaration is its first word after the
    -- keyword, and on it the declaration is shown, not looked up.
    declares (Span from _) w = case drop 1 (wordsAt (T.take 200 (T.drop from (analysisText analysis)))) of
      ((_, first) : _) -> first == w
      [] -> False
    render = renderTypeAlone . named
    -- A variant written out, whose cases are a declared type's, is that type.
    named = \case
      TypeVariant cases Nothing
        | Just name <- M.lookup (S.fromList (map fst cases)) (analysisVariants analysis) -> TypeNamed name []
      TypeVariant cases tailVar -> TypeVariant [(l, named t) | (l, t) <- cases] tailVar
      TypeRecord fields tailVar -> TypeRecord [(l, named t) | (l, t) <- fields] tailVar
      TypeFun from row to -> TypeFun (map named from) row (named to)
      TypeNamed name args -> TypeNamed name (map named args)
      TypeArray held -> TypeArray (named held)
      TypeApply held args -> TypeApply (named held) (map named args)
      other -> other
    units = [u | u <- analysisUnits analysis, covers (typedUnitSpan u)]
    nodes = [(typedSpan t, t) | u <- units, tree <- typedUnitTrees u, t <- everyNode tree, typedSpan t /= Span 0 0]
    covers (Span from to) = from <= offset && offset <= max from to
    width (Span from to) = to - from
    everyNode (Expr ann body) = ann : concatMap everyNode (toList body)
    -- The head of a binding: after the unit starts, before its first node.
    -- On the name, its scheme; on a parameter, that argument of the name's
    -- type, since a parameter the parser turned into a lambda has no node
    -- of its own.
    header = case [u | u <- units, not (null (typedUnitNames u)), inHead u] of
      (u : _) -> case wordIn u of
        Just (Parameter n) | ((_, scheme) : _) <- typedUnitNames u, Just ty <- argument n (schemeType scheme) -> Just (render ty)
        Just Signature | Just w <- word, Just named' <- M.lookup w (analysisTypes analysis) -> Just named'
        _ -> Just (foldr1 (\a b -> a <> "\n" <> b) [T.unpack name <> ": " <> renderSchemeWith named scheme | (Identifier name, scheme) <- typedUnitNames u])
      [] -> Nothing
    -- Which word of the head the cursor is on: @let@, @rec@, the name, the
    -- parameters, then a signature or the @=@.
    wordIn u =
      let Span from _ = typedUnitSpan u
          headText = T.take (offset - from + 64) (T.drop from (analysisText analysis))
          words' = [(from + at, w) | (at, w) <- wordsAt headText]
          names = takeWhile (\(_, w) -> w /= ":" && w /= "=") (dropWhile (\(_, w) -> w == "let" || w == "rec") words')
          signatureStart = [at | (at, ":") <- take 1 (dropWhile (\(_, w) -> w /= ":" && w /= "=") words')]
       in case [i | (i, (at, w)) <- zip [0 :: Int ..] names, at <= offset, offset <= at + T.length w] of
            (0 : _) -> Just Name
            (i : _) -> Just (Parameter (i - 1))
            [] -> case signatureStart of
              (at : _) | at < offset -> Just Signature
              _ -> Nothing
    -- The n-th argument of a function type.
    argument n = \case
      TypeFun from _ _ -> listToMaybe (drop n from)
      _ -> Nothing
    inHead u = case [spanStart (typedSpan (exprAnn tree)) | tree <- typedUnitTrees u] of
      [] -> False
      starts -> offset < minimum starts
    -- On a tie the later node wins: it is inside the earlier one. A
    -- lambda the parser made for a parameter has its body's span, and the
    -- body is what the cursor is on.
    minimumOn f = foldr1 (\a b -> if f a < f b then a else b)

data HeadWord = Name | Parameter Int | Signature

-- | What an editor shows on hover, as markdown.
--
-- On a type's name, wherever it is written, its doc and its declaration,
-- every field with its type and its default. On a case, its doc, what
-- building it takes, and its type's declaration. On a field's name in a
-- record, a field read or a spread, the field as its type declares it,
-- with its doc. Anywhere else, the type of what is there: see 'typeAt'.
--
-- A type declared in another file is shown the same way: its docs go with
-- the declaration through linking.
hoverAt :: Analysis -> Int -> Maybe Text
hoverAt analysis offset
  | Just w <- word,
    startsUpper w,
    Just decl <- M.lookup w (analysisCaseTypes analysis) =
      Just (described (memberDoc (tdDocs decl) w) (maybe [] pure (M.lookup w (analysisCases analysis)) <> [shown decl]))
  | Just w <- word,
    startsUpper w,
    Just decl <- M.lookup w (analysisTypeDecls analysis) =
      Just (described (docLines (docsOwn (tdDocs decl))) [shown decl])
  | Just w <- word,
    not (startsUpper w),
    Just decl <- fieldOwner w,
    Just field <- declaredField decl w =
      Just (described (memberDoc (tdDocs decl) w) [unhashed (T.unpack (written (unTyName (tdName decl))) <> " { " <> field <> " }")])
  | otherwise = (\t -> described [] [t]) <$> typeAt analysis offset
  where
    word = wordAt (analysisText analysis) offset
    startsUpper w = maybe False (isUpper . fst) (T.uncons w)
    shown decl = unhashed (typeDecl decl)
    described doc blocks =
      T.intercalate "\n\n" ([T.intercalate "\n" doc | not (null doc)] <> ["```\n" <> T.pack b <> "\n```" | b <- blocks])
    -- The record a field name is in, when the cursor is on a label: a
    -- name with @:@ after it, or @.@ before it. The smallest node under the
    -- cursor that is a record with that field, a spread that sets it, or a
    -- read of it, says which. A default the record leaves out is filled in
    -- at its brackets, so the smallest node there is not always the record.
    onLabel =
      let text = analysisText analysis
          start = T.length (T.dropWhileEnd nameChar (T.take offset text))
          end = offset + T.length (T.takeWhile nameChar (T.drop offset text))
          next = T.take 1 (T.dropWhile (== ' ') (T.drop end text))
          previous = T.takeEnd 1 (T.take start text)
       in next == ":" || previous == "."
    nameChar c = isAlphaNum c || c == '_' || c == '\''
    fieldOwner w =
      let nodes = [e | u <- analysisUnits analysis, covers (typedUnitSpan u), tree <- typedUnitTrees u, e <- everyExpr tree, typedSpan (exprAnn e) /= Span 0 0, covers (typedSpan (exprAnn e))]
          owners =
            [ ty
            | onLabel,
              e <- sortOn (width . typedSpan . exprAnn) nodes,
              ty <- case exprBody e of
                Field subject (Label l) | written l == w -> [typedType (exprAnn subject)]
                Record fields | any (\(Label l, _) -> written l == w) fields -> [typedType (exprAnn e)]
                Spread _ fields | any (\(Label l, _) -> written l == w) fields -> [typedType (exprAnn e)]
                _ -> []
            ]
       in case owners of
            (ty : _) -> recordOf w ty
            [] -> Nothing
    recordOf w = \case
      TypeNamed name _ -> M.lookup (written (unTyName name)) (analysisTypeDecls analysis)
      TypeRecord fields tailVar ->
        let labels = S.fromList [written l | (Label l, _) <- fields]
            declared = [d | d <- M.elems (analysisTypeDecls analysis), TRecord own <- [tdType d], let mine = S.fromList [written l | (Label l, _) <- own], w `S.member` mine]
            fits d = case tdType d of
              TRecord own ->
                let mine = S.fromList [written l | (Label l, _) <- own]
                 in if tailVar == Nothing then mine == labels else labels `S.isSubsetOf` mine
              _ -> False
         in case filter fits declared of
              [d] -> Just d
              _ -> case declared of
                [d] -> Just d
                _ -> Nothing
      _ -> Nothing
    covers (Span from to) = from <= offset && offset <= max from to
    width (Span from to) = to - from
    everyExpr e = e : concatMap everyExpr (toList (exprBody e))

-- | The word the offset is in, or just after.
wordAt :: Text -> Int -> Maybe Text
wordAt text offset =
  case [w | (at, w) <- wordsAt (T.take 200 (T.drop from text)), from + at <= offset, offset <= from + at + T.length w, nameStart w] of
    (w : _) -> Just w
    [] -> Nothing
  where
    from = max 0 (offset - 100)
    nameStart w = maybe False (\(c, _) -> isAlphaNum c || c == '_') (T.uncons w)

-- | A name the way a program writes it: without the part after @#@ that
-- linking gives what a file imports.
written :: Text -> Text
written = T.takeWhile (/= '#')

-- | Text with every linked name's @#@ part taken out.
unhashed :: String -> String
unhashed = \case
  '#' : rest -> unhashed (dropWhile isHashChar rest)
  c : rest -> c : unhashed rest
  [] -> []
  where
    isHashChar c = isAlphaNum c

unTyName :: TyName -> Text
unTyName (TyName n) = n

-- | Each word of a text, with where it starts. A word is a run of letters,
-- digits, @_@ and @'@, or one of @:@ and @=@.
wordsAt :: Text -> [(Int, Text)]
wordsAt = go 0
  where
    go at text = case T.uncons text of
      Nothing -> []
      Just (c, rest)
        | nameChar c -> let (w, after) = T.span nameChar text in (at, w) : go (at + T.length w) after
        | c == ':' || c == '=' -> (at, T.singleton c) : go (at + 1) rest
        | otherwise -> go (at + 1) rest
    nameChar c = isAlphaNum c || c == '_' || c == '\''

-- | How many statements one pass may skip before it stops trying.
skipLimit :: Int
skipLimit = 50

-- | What checking a file found: every error in it, and every unit of its
-- own that checked, typed, for what an editor asks about a place.
data Analysis = Analysis
  { analysisDiagnostics :: [Diagnostic],
    -- | What is most likely a mistake, and stops nothing: see
    -- "Compiler.Warn". There are none while a syntax error skips a
    -- statement, because what the statement read would look unread.
    analysisWarnings :: [Diagnostic],
    analysisUnits :: [TypedUnit],
    -- | Each type and effect the file declares, where it is, written out.
    analysisDeclarations :: [(Span, String)],
    -- | The text that was checked, for what the head of a binding says.
    analysisText :: Text,
    -- | Each declared variant with no parameters, by its cases. Inference
    -- gives a match on @Red@ and @Green@ the variant written out, and a
    -- case belongs to one type, so its cases name it.
    analysisVariants :: M.Map (S.Set Label) TyName,
    -- | Each type the file can name, its own and what it imports, by the
    -- name a program writes, written out.
    analysisTypes :: M.Map Text String,
    -- | Each case, by the name a program writes: what building it takes and
    -- gives, @Red: colour@ or @Cons: {head: a, tail: list<a>} -> list<a>@.
    analysisCases :: M.Map Text String,
    -- | Each type the file can name, by the name a program writes, with its
    -- docs: its own and what it imports.
    analysisTypeDecls :: M.Map Text TypeDecl,
    -- | The type each case is of, by the name a program writes.
    analysisCaseTypes :: M.Map Text TypeDecl
  }

-- | Every error in a file, and the type cache, which goes on to the next
-- call so an edit checks only what changed.
diagnose :: TypeCache -> Files -> FilePath -> ([Diagnostic], TypeCache)
diagnose cache files path = let (found, cache') = analyse cache files path in (analysisDiagnostics found, cache')

-- | The file may be one a build starts from or a library: neither is asked
-- of it. Its text is the one in the files given, which an editor fills with
-- what it has open.
analyse :: TypeCache -> Files -> FilePath -> (Analysis, TypeCache)
analyse cache files path = let (found, (cache', _)) = analyseKept (cache, mempty) files path in (found, cache')

-- | 'analyse', with each library as the check before visited it, which is
-- taken as it is when nothing it read has changed. What comes back goes on
-- to the next check.
analyseKept :: (TypeCache, M.Map FilePath Visit) -> Files -> FilePath -> (Analysis, (TypeCache, M.Map FilePath Visit))
analyseKept (cache, visits) files path = go skipLimit text [] []
  where
    entry = tidy path
    text = M.findWithDefault T.empty entry files

    go left current found skipped =
      case linkWrittenKept visits cache (M.insert entry current files) entry of
        Left (EntryFailed err)
          | left > 0,
            Just (current', name) <- skip current (spanStart (parseSpan err)),
            current' /= current ->
              go (left - 1) current' (parseDiagnostic err : found) (name <> skipped)
        Left err -> (Analysis (reverse found <> [loadDiagnostic current err]) [] [] [] text M.empty M.empty M.empty M.empty M.empty, (cache, visits))
        Right (Linked program asWritten imports _ checked _ _ visits', cache') ->
          -- Each library value comes as its own file's check left it.
          let (typeErrors, typedUnits, cache'') = typecheckEveryUnitWith checked cache' program
              testErrors = [e | Left e <- prepareEachTest cache'' program]
              typed =
                [ Diagnostic (typeErrorSpan e) (typeErrorMessage e)
                | e <- typeErrors,
                  not (aboutSkipped skipped e)
                ]
              tested =
                [ Diagnostic (testErrorSpan e) (testErrorMessage e)
                | e <- testErrors
                ]
              -- A library's units are checked too, and their spans are in
              -- other files: see 'Compiler.Load.fileBase'. Only this file's
              -- own are kept.
              own = [u | u <- typedUnits, spanStart (typedUnitSpan u) < ownSpans]
              -- A type or effect every program has is at nowhere, and a
              -- library's is in another file.
              ownHere at = spanEnd at > 0 && spanStart at < ownSpans
              declared =
                [(tdSpan d, typeDecl d) | d <- pTypes program, ownHere (tdSpan d)]
                  <> [(edSpan d, effectSignature d) | d <- pDecls program, ownHere (edSpan d)]
              variants =
                M.fromList
                  [ (S.fromList (map fst variant), tdName d)
                  | d <- pTypes program,
                    null (tdParams d),
                    TVariant variant <- [tdType d]
                  ]
              types = M.fromList [(written (unTyName (tdName d)), unhashed (typeDecl d)) | d <- pTypes program]
              cases =
                M.fromList
                  [ (written c, T.unpack (written c) <> ": " <> building (T.unpack (written (unTyName (tdName d))) <> parameters (tdParams d)) payload)
                  | d <- pTypes program,
                    TVariant variant <- [tdType d],
                    (Label c, payload) <- variant
                  ]
              building result = \case
                TUnit -> result
                payload -> unhashed (printType 0 1 payload) <> " -> " <> result
              parameters [] = ""
              parameters ps = "<" <> foldr1 (\a b -> a <> ", " <> b) [T.unpack p | TyVar p <- ps] <> ">"
              typeDecls = M.fromList [(written (unTyName (tdName d)), d) | d <- pTypes program]
              caseTypes =
                M.fromList
                  [ (written c, d)
                  | d <- pTypes program,
                    TVariant variant <- [tdType d],
                    (Label c, _) <- variant
                  ]
              warned
                | null found = [Diagnostic at message | Warning at message <- warnings current asWritten imports]
                | otherwise = []
           in (Analysis (nub (reverse found <> typed <> tested)) warned own declared text variants types cases typeDecls caseTypes, (cache'', visits'))

    aboutSkipped skipped = \case
      UnboundVariable _ (Identifier name) -> name `elem` skipped
      _ -> False

    parseSpan = \case
      Syntax at _ _ -> at
      Resolve err -> resolveSpan err

    parseDiagnostic = \case
      Syntax at message notes -> Diagnostic at (unlines' (message : notes))
      Resolve err -> Diagnostic (resolveSpan err) (resolveMessage err)

    -- An error outside the file's own statements: an import, or a library
    -- that does not check. One that names a place in this file goes there,
    -- and anything else goes at the top.
    loadDiagnostic current = \case
      ImportFailed "input" _ err -> Diagnostic (importSpan err) (importMessage err)
      other -> Diagnostic (Span 0 0) (renderLoadError current other)

    unlines' = foldr1 (\a b -> a <> "\n" <> b)

-- | The file with the statement at this offset replaced by spaces, and the
-- names it bound. Nothing when there is no statement there.
--
-- An error at the very start of a statement is most often the one before
-- it, left unfinished, so that is the one skipped.
skip :: Text -> Int -> Maybe (Text, [Text])
skip text at = case [s | s <- starts, s <= at] of
  [] -> Nothing
  before ->
    let from = if last before == at && length before > 1 then last (init before) else last before
        to = case [s | s <- starts, s > from] of
          (next : _) -> next
          [] -> T.length text
        (head', rest) = T.splitAt from text
        (statement, tail') = T.splitAt (to - from) rest
     in Just (head' <> T.map blank statement <> tail', boundBy statement)
  where
    starts = statementStarts text
    blank c = if c == '\n' then '\n' else ' '

-- | Where each statement starts: every line that begins with one of the
-- words a statement of a file's block begins with. A comment above a
-- statement belongs to the one before it, which is harmless: skipping it
-- skips a comment.
statementStarts :: Text -> [Int]
statementStarts text = [offset | (offset, line) <- lineStarts, any (`startsWord` line) keywords]
  where
    keywords = ["let", "type", "effect", "test", "property", "bench", "import", "export"]
    lineStarts = zip (scanl (\n line -> n + T.length line + 1) 0 ls) ls
    ls = T.splitOn "\n" text
    startsWord word line =
      word `T.isPrefixOf` line
        && maybe True (not . nameChar) (fst <$> T.uncons (T.drop (T.length word) line))
    nameChar c = isAlphaNum c || c == '_' || c == '\''

-- | The name a statement binds, when it is a binding: @let x@, @let rec f@.
boundBy :: Text -> [Text]
boundBy statement = case dropExport (T.words (T.takeWhile (/= '\n') statement)) of
  ("let" : "rec" : name : _) -> [cleaned name]
  ("let" : name : _) -> [cleaned name]
  _ -> []
  where
    dropExport = \case
      ("export" : rest) -> rest
      other -> other
    cleaned = T.takeWhile (\c -> isAlphaNum c || c == '_' || c == '\'')
