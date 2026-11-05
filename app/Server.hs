{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The language server: @compiler --lsp@, over standard input and output.
--
-- It checks a file when the editor opens it, changes it or saves it, and
-- publishes every error in it: see "Compiler.Diagnose". The text checked is
-- the editor's, unsaved edits and all; what the file imports is read from
-- disk. The type cache goes from one check to the next, so an edit checks
-- only the units it changed.
module Server (serve) where

import Compiler.Diagnose qualified as D
import Compiler.Load (readFiles, tidy)
import Compiler.Typecheck (TypeCache, emptyTypeCache)
import Compiler.Types (Span (..))
import Control.Lens ((^.))
import Control.Monad.IO.Class (liftIO)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Language.LSP.Diagnostics (partitionBySource)
import Language.LSP.Protocol.Lens qualified as L
import Language.LSP.Protocol.Message
import Language.LSP.Protocol.Types
import Language.LSP.Server
import Language.LSP.VFS (virtualFileText, virtualFileVersion)

serve :: IO Int
serve = do
  cache <- newIORef emptyTypeCache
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

handlers :: IORef TypeCache -> Handlers (LspM ())
handlers cache =
  mconcat
    [ notificationHandler SMethod_Initialized (\_ -> pure ()),
      notificationHandler SMethod_TextDocumentDidOpen $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidChange $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidSave $ \message ->
        check cache (message ^. L.params . L.textDocument . L.uri),
      notificationHandler SMethod_TextDocumentDidClose (\_ -> pure ()),
      notificationHandler SMethod_WorkspaceDidChangeConfiguration (\_ -> pure ()),
      notificationHandler SMethod_SetTrace (\_ -> pure ())
    ]

-- | Check one open file, and publish what is wrong with it: every error, or
-- none, which clears what an earlier check said.
check :: IORef TypeCache -> Uri -> LspM () ()
check cache uri = do
  let normal = toNormalizedUri uri
  open <- getVirtualFile normal
  case (open, uriToFilePath uri) of
    (Just file, Just path) -> do
      let text = virtualFileText file
      found <- liftIO $ do
        onDisk <- readFiles path
        let files = M.insert (tidy path) text onDisk
        before <- readIORef cache
        let (diagnostics, after) = D.diagnose before files path
        writeIORef cache after
        pure diagnostics
      publishDiagnostics 100 normal (Just (virtualFileVersion file)) (partitionBySource (map (toLsp text) found))
    _ -> pure ()

-- | An error the way the protocol has it: a range of lines and columns, and
-- a message.
toLsp :: Text -> D.Diagnostic -> Diagnostic
toLsp text (D.Diagnostic (Span from to) message) =
  Diagnostic
    { _range = Range (position text from) (position text (max from to)),
      _severity = Just DiagnosticSeverity_Error,
      _code = Nothing,
      _codeDescription = Nothing,
      _source = Just "handler",
      _message = T.pack message,
      _tags = Nothing,
      _relatedInformation = Nothing,
      _data_ = Nothing
    }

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
