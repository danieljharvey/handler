{-# LANGUAGE OverloadedStrings #-}

-- | Spans of a build: how long each step took, as JSON lines.
--
-- @HANDLER_TRACE=path@ turns them on, and each span is a line added to the
-- file when the span ends. With no @HANDLER_TRACE@, a span costs nothing
-- and writes nothing.
--
-- A line has the form gui's hot host writes to @.build/trace.jsonl@:
--
-- > {"kind":"span","name":"typecheck","id":7,"parent":6,"root":6,"start_us":…,"ms":12.5,"fields":{…}}
--
-- A program that runs the compiler can put the compiler's spans under one
-- of its own: @HANDLER_TRACE_PARENT@ names the parent of the compiler's
-- first span, and @HANDLER_TRACE_ROOT@ the root of its trace.
--
-- Most of the compiler is pure, and lazy. A span times what its action
-- forces, so each step gives 'traced' a value it forces to normal form or
-- near it (see 'Compiler.Trace.forced'). What a step leaves unforced is
-- counted in the span that forces it.
module Compiler.Trace
  ( Tracer,
    Field (..),
    openTracer,
    noTracer,
    traced,
    tracedWith,
    forced,
  )
where

import Control.Exception (evaluate, finally)
import Data.Bits (shiftL, (.&.))
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef, writeIORef)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import Data.Time.Clock.POSIX (getPOSIXTime)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Numeric (showFFloat)
import System.Environment (lookupEnv)
import System.IO (Handle, IOMode (AppendMode), hFlush, hSetEncoding, openFile, utf8)
import Text.Printf (printf)
import Text.Read (readMaybe)

-- | Where spans go, and which span is open now.
data Tracer = Tracer (Maybe Sink)

data Sink = Sink
  { sinkHandle :: Handle,
    -- | The root of the trace: what @HANDLER_TRACE_ROOT@ said, else the
    -- compiler's first span.
    sinkRoot :: IORef (Maybe Word64),
    -- | The open span, which a new span is under.
    sinkOpen :: IORef (Maybe Word64),
    sinkNext :: IORef Word64
  }

-- | A value of a span's field.
data Field
  = FieldInt Int
  | FieldText String
  | FieldBool Bool

-- | The tracer @HANDLER_TRACE@ asks for, or one that writes nothing.
openTracer :: IO Tracer
openTracer = do
  said <- lookupEnv "HANDLER_TRACE"
  case said of
    Nothing -> pure noTracer
    Just "" -> pure noTracer
    Just path -> do
      handle <- openFile path AppendMode
      hSetEncoding handle utf8
      parent <- (>>= readMaybe) <$> lookupEnv "HANDLER_TRACE_PARENT"
      root <- (>>= readMaybe) <$> lookupEnv "HANDLER_TRACE_ROOT"
      -- Ids from the time the compiler started, so two runs that write to
      -- one file do not share one. They stay below 2^53, which a JSON
      -- reader keeps exact.
      now <- getMonotonicTimeNSec
      rooted <- newIORef root
      opened <- newIORef parent
      next <- newIORef (((now `div` 1000) .&. 0x1FFFFF) `shiftL` 31)
      pure (Tracer (Just (Sink handle rooted opened next)))

-- | A tracer that writes nothing.
noTracer :: Tracer
noTracer = Tracer Nothing

-- | Run an action in a span.
traced :: Tracer -> String -> [(String, Field)] -> IO a -> IO a
traced tracer name fields = tracedWith tracer name fields (const [])

-- | Run an action in a span, and add fields from what it gave back.
tracedWith :: Tracer -> String -> [(String, Field)] -> (a -> [(String, Field)]) -> IO a -> IO a
tracedWith (Tracer Nothing) _ _ _ action = action
tracedWith (Tracer (Just sink)) name fields after action = do
  self <- atomicModifyIORef' (sinkNext sink) (\n -> (n + 1, n + 1))
  parent <- readIORef (sinkOpen sink)
  root <- atomicModifyIORef' (sinkRoot sink) $ \case
    Just r -> (Just r, r)
    Nothing -> (Just self, self)
  writeIORef (sinkOpen sink) (Just self)
  startUs <- (\t -> floor (t * 1000000) :: Integer) <$> getPOSIXTime
  started <- getMonotonicTimeNSec
  result <- action `finally` writeIORef (sinkOpen sink) parent
  ended <- getMonotonicTimeNSec
  let ms = fromIntegral (ended - started) / 1e6 :: Double
  TIO.hPutStrLn (sinkHandle sink) $
    T.concat
      [ "{\"kind\":\"span\",\"name\":",
        quoted (T.pack name),
        ",\"id\":",
        shown self,
        ",\"parent\":",
        maybe "null" shown parent,
        ",\"root\":",
        shown root,
        ",\"start_us\":",
        shown startUs,
        ",\"ms\":",
        T.pack (showFFloat (Just 3) ms ""),
        ",\"fields\":{",
        T.intercalate "," [quoted (T.pack k) <> ":" <> value v | (k, v) <- fields <> after result],
        "}}"
      ]
  hFlush (sinkHandle sink)
  pure result
  where
    value = \case
      FieldInt n -> shown n
      FieldText t -> quoted (T.pack t)
      FieldBool b -> if b then "true" else "false"

-- | Force a value to weak head normal form, inside the span that wants it
-- counted.
forced :: a -> IO a
forced = evaluate

shown :: (Show a) => a -> Text
shown = T.pack . show

-- | A JSON string.
quoted :: Text -> Text
quoted t = "\"" <> T.concatMap escape t <> "\""
  where
    escape = \case
      '"' -> "\\\""
      '\\' -> "\\\\"
      '\n' -> "\\n"
      '\r' -> "\\r"
      '\t' -> "\\t"
      c
        | c < ' ' -> T.pack (printf "\\u%04x" (fromEnum c))
        | otherwise -> T.singleton c
