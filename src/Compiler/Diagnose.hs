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
-- @test@, @property@ or @import@ to the next. Spaces keep every offset after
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
    diagnose,
    statementStarts,
  )
where

import Compiler.Load (Files, LoadError (..), importMessage, importSpan, linkAnyCached, renderLoadError, tidy)
import Compiler.Test (prepareEachTest, testErrorMessage, testErrorSpan)
import Compiler.Typecheck (TypeCache, typeErrorMessage, typeErrorSpan, typecheckEveryUnit)
import Compiler.Typecheck.Types (TypeError (..))
import Compiler.Types (Identifier (..), Span (..))
import Data.Char (isAlphaNum)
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

-- | How many statements one pass may skip before it stops trying.
skipLimit :: Int
skipLimit = 50

-- | Every error in a file, and the type cache, which goes on to the next
-- call so an edit checks only what changed.
--
-- The file may be one a build starts from or a library: neither is asked
-- of it. Its text is the one in the files given, which an editor fills with
-- what it has open.
diagnose :: TypeCache -> Files -> FilePath -> ([Diagnostic], TypeCache)
diagnose cache files path = go skipLimit text [] []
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
        Left err -> (reverse found <> [loadDiagnostic current err], cache)
        Right (program, cache') ->
          let (typeErrors, cache'') = typecheckEveryUnit cache' program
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
           in (nub (reverse found <> typed <> tested), cache'')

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
    keywords = ["let", "type", "effect", "test", "property", "import"]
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
