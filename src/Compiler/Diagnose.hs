{-# LANGUAGE OverloadedStrings #-}

-- | Every error in one file, for an editor that shows them all at once.
--
-- The compiler stops at its first error, which is right for a build. An
-- editor needs the rest too, so one missing @;@ does not hide every type
-- error after it.
--
-- __A syntax error skips its statement.__ The file is linked; when that
-- fails on a syntax error in this file, the error is kept, the statement it
-- is in is replaced with spaces, and the file is linked again. A statement
-- is everything from one line that starts with @let@, @type@, @effect@,
-- @test@, @property@, @bench@ or @import@ to the next. Spaces keep every offset after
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
    diagnose,
    typeAt,
    statementStarts,
  )
where

import Compiler.Load (Files, LoadError (..), importMessage, importSpan, linkAnyCached, renderLoadError, tidy)
import Compiler.Test (prepareEachTest, testErrorMessage, testErrorSpan)
import Compiler.Typecheck (TypeCache, TypedUnit (..), renderSchemeWith, renderTypeAlone, typeErrorMessage, typeErrorSpan, typecheckEveryUnit)
import Compiler.Typecheck.Types (Scheme (..), Type (..), TypeError (..), Typed (..))
import Compiler.Print (effectSignature, printType, typeDecl)
import Compiler.Types (EffectDecl (..), Expr (..), Identifier (..), Label (..), Program (..), Span (..), Ty (..), TyName (..), TyVar (..), TypeDecl (..))
import Data.Set qualified as S
import Data.Foldable (toList)
import Data.Char (isAlphaNum, isUpper)
import Data.List (nub)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Parser (ParseError (..), resolveMessage, resolveSpan)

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
      TypeFun from row to -> TypeFun (named from) row (named to)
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
      TypeFun from _ to -> if n == 0 then Just from else argument (n - 1) to
      _ -> Nothing
    inHead u = case [spanStart (typedSpan (exprAnn tree)) | tree <- typedUnitTrees u] of
      [] -> False
      starts -> offset < minimum starts
    -- On a tie the later node wins: it is inside the earlier one. A
    -- lambda the parser made for a parameter has its body's span, and the
    -- body is what the cursor is on.
    minimumOn f = foldr1 (\a b -> if f a < f b then a else b)

data HeadWord = Name | Parameter Int | Signature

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
    analysisCases :: M.Map Text String
  }

-- | Every error in a file, and the type cache, which goes on to the next
-- call so an edit checks only what changed.
diagnose :: TypeCache -> Files -> FilePath -> ([Diagnostic], TypeCache)
diagnose cache files path = let (found, cache') = analyse cache files path in (analysisDiagnostics found, cache')

-- | The file may be one a build starts from or a library: neither is asked
-- of it. Its text is the one in the files given, which an editor fills with
-- what it has open.
analyse :: TypeCache -> Files -> FilePath -> (Analysis, TypeCache)
analyse cache files path = go skipLimit text [] []
  where
    entry = tidy path
    text = M.findWithDefault T.empty entry files

    go left current found skipped =
      case linkAnyCached cache (M.insert entry current files) entry of
        Left (EntryFailed err)
          | left > 0,
            Just (current', name) <- skip current (spanStart (parseSpan err)),
            current' /= current ->
              go (left - 1) current' (parseDiagnostic err : found) (name <> skipped)
        Left err -> (Analysis (reverse found <> [loadDiagnostic current err]) [] [] text M.empty M.empty M.empty, cache)
        Right (program, cache') ->
          let (typeErrors, typedUnits, cache'') = typecheckEveryUnit cache' program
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
           in (Analysis (nub (reverse found <> typed <> tested)) own declared text variants types cases, cache'')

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
-- it, missing its @;@, so that is the one skipped.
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
    keywords = ["let", "type", "effect", "test", "property", "bench", "import"]
    lineStarts = zip (scanl (\n line -> n + T.length line + 1) 0 ls) ls
    ls = T.splitOn "\n" text
    startsWord word line =
      word `T.isPrefixOf` line
        && maybe True (not . nameChar) (fst <$> T.uncons (T.drop (T.length word) line))
    nameChar c = isAlphaNum c || c == '_' || c == '\''

-- | The name a statement binds, when it is a binding: @let x@, @let rec f@.
boundBy :: Text -> [Text]
boundBy statement = case T.words (T.takeWhile (/= '\n') statement) of
  ("let" : "rec" : name : _) -> [cleaned name]
  ("let" : name : _) -> [cleaned name]
  _ -> []
  where
    cleaned = T.takeWhile (\c -> isAlphaNum c || c == '_' || c == '\'')
