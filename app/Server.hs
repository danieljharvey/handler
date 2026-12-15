{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The language server: @compiler --lsp@, over standard input and output.
--
-- It checks a file when the editor opens it, changes it or saves it, and
-- publishes every error and warning in it: see "Compiler.Diagnose" and
-- "Compiler.Warn". What a check found
-- is kept for each open file, so a hover, which asks what is under the
-- cursor, is answered from it with no new work: a type's declaration and
-- docs, a field's or a case's, or the type of what is there. See
-- 'D.hoverAt'. The text checked is
-- the editor's, unsaved edits and all; what the file imports is read from
-- disk. The type cache goes from one check to the next, so an edit checks
-- only the units it changed.
--
-- Go to definition on an import goes to the file its path names, or to
-- where that file declares a name the import brings. On a name the code
-- uses, it goes to where that name is bound: in this file, or in the file
-- an import brings it from. See 'D.definitionAt'.
module Server (serve) where

import Compiler.Diagnose qualified as D
import Compiler.Load (Visit, readFiles, tidy)
import Compiler.Typecheck (TypeCache, emptyTypeCache)
import Compiler.Types (Span (..))
import Control.Lens ((^.))
import Control.Monad.IO.Class (liftIO)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Language.LSP.Diagnostics (partitionBySource)
import Language.LSP.Protocol.Lens qualified as L
import Language.LSP.Protocol.Message
import Language.LSP.Protocol.Types
import Language.LSP.Server
import Language.LSP.VFS (virtualFileText, virtualFileVersion)

-- | The type cache and each library as it was last visited, and for each
-- open file the text that was checked and what checking it found.
data World = World
  { worldCache :: IORef (TypeCache, M.Map FilePath Visit),
    worldFiles :: IORef (M.Map NormalizedUri (Text, D.Analysis))
  }

serve :: IO Int
serve = do
  cache <- World <$> newIORef (emptyTypeCache, M.empty) <*> newIORef M.empty
  runServer
    ServerDefinition
      { defaultConfig = (),
        configSection = "handler",
        parseConfig = \_ _ -> Right (),
        onConfigChange = const (pure ()),
        doInitialize = \env _ -> pure (Right env),
        staticHandlers = const (handlers cache),
        interpretHandler = \env -> Iso (runLspT env) liftIO,
        options =
          defaultOptions
            { optTextDocumentSync =
                Just
                  TextDocumentSyncOptions
                    { _openClose = Just True,
                      _change = Just TextDocumentSyncKind_Full,
                      _willSave = Nothing,
                      _willSaveWaitUntil = Nothing,
                      _save = Just (InR (SaveOptions (Just False)))
                    }
            }
      }

handlers :: World -> Handlers (LspM ())
handlers cache =
  mconcat
    [ notificationHandler SMethod_Initialized (\_ -> pure ()),
      notificationHandler SMethod_TextDocumentDidOpen $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidChange $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidSave $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidClose $ \message ->
        liftIO (modifyIORef' (worldFiles cache) (M.delete (toNormalizedUri (message ^. L.params . L.textDocument . L.uri)))),
      requestHandler SMethod_TextDocumentHover $ \request respond -> do
        let uri = request ^. L.params . L.textDocument . L.uri
            at = request ^. L.params . L.position
        known <- liftIO (M.lookup (toNormalizedUri uri) <$> readIORef (worldFiles cache))
        respond . Right $ case known >>= \(text, analysis) -> D.hoverAt analysis (offsetOf text at) of
          Just shown -> InL (Hover (InL (MarkupContent MarkupKind_Markdown shown)) Nothing)
          Nothing -> InR Null,
      requestHandler SMethod_TextDocumentDefinition $ \request respond -> do
        let uri = request ^. L.params . L.textDocument . L.uri
            at = request ^. L.params . L.position
        known <- liftIO (M.lookup (toNormalizedUri uri) <$> readIORef (worldFiles cache))
        found <- case (known, uriToFilePath uri) of
          (Just (text, _), Just path) -> liftIO $ do
            onDisk <- readFiles path
            let files = M.insert (tidy path) text onDisk
            pure $ do
              (target, offset) <- D.definitionAt files path (offsetOf text at)
              targetText <- M.lookup target files
              let here = position targetText offset
              pure (Location (filePathToUri target) (Range here here))
          _ -> pure Nothing
        respond . Right $ case found of
          Just location -> InL (Definition (InL location))
          Nothing -> InR (InR Null),
      notificationHandler SMethod_WorkspaceDidChangeConfiguration (\_ -> pure ()),
      notificationHandler SMethod_SetTrace (\_ -> pure ())
    ]

-- | Check one open file, and publish what is wrong with it: every error and
-- warning, or none, which clears what an earlier check said.
check :: World -> Uri -> LspM () ()
check cache uri = do
  let normal = toNormalizedUri uri
  open <- getVirtualFile normal
  case (open, uriToFilePath uri) of
    (Just file, Just path) -> do
      let text = virtualFileText file
      found <- liftIO $ do
        onDisk <- readFiles path
        let files = M.insert (tidy path) text onDisk
        before <- readIORef (worldCache cache)
        let (analysis, after) = D.analyseKept before files path
        writeIORef (worldCache cache) after
        modifyIORef' (worldFiles cache) (M.insert normal (text, analysis))
        pure (map (toLsp text DiagnosticSeverity_Error Nothing) (D.analysisDiagnostics analysis) <> map (toLsp text DiagnosticSeverity_Warning (Just [DiagnosticTag_Unnecessary])) (D.analysisWarnings analysis))
      publishDiagnostics 100 normal (Just (virtualFileVersion file)) (partitionBySource found)
    _ -> pure ()

-- | An error or a warning the way the protocol has it: a range of lines
-- and columns, how bad it is, and a message. A warning is about something
-- nothing uses, which the tag lets an editor show faded.
toLsp :: Text -> DiagnosticSeverity -> Maybe [DiagnosticTag] -> D.Diagnostic -> Diagnostic
toLsp text severity tags (D.Diagnostic (Span from to) message) =
  Diagnostic
    { _range = Range (position text from) (position text (max from to)),
      _severity = Just severity,
      _code = Nothing,
      _codeDescription = Nothing,
      _source = Just "handler",
      _message = T.pack message,
      _tags = tags,
      _relatedInformation = Nothing,
      _data_ = Nothing
    }

-- | The offset in characters of a line and a column, the other way from
-- 'position'. A column past the end of its line is the end of it.
offsetOf :: Text -> Position -> Int
offsetOf text (Position line column) =
  sum (map ((+ 1) . T.length) before) + go (fromIntegral column :: Int) (T.unpack here)
  where
    (before, rest) = splitAt (fromIntegral line) (T.splitOn "\n" text)
    here = case rest of
      (l : _) -> l
      [] -> T.empty
    go left (c : cs)
      | left > 0 = 1 + go (left - (if fromEnum c > 0xFFFF then 2 else 1)) cs
    go _ _ = 0

-- | Where an offset in characters is, as a line and a column. A column is
-- counted in UTF-16 units, as the protocol counts it, so a character outside
-- the Basic Multilingual Plane, such as an emoji, takes two.
position :: Text -> Int -> Position
position text offset =
  Position (fromIntegral (T.count "\n" before)) (fromIntegral (sum (map width (T.unpack column))))
  where
    before = T.take offset text
    column = T.takeWhileEnd (/= '\n') before
    width c = if fromEnum c > 0xFFFF then 2 else 1 :: Int
