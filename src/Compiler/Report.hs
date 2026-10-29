{-# LANGUAGE OverloadedStrings #-}

-- | An error, against the source it came from.
--
-- Every error in the compiler carries a 'Span', and every one of them is
-- rendered here. The message goes at the top, and the lines the span covers
-- go under it with the span marked.
--
-- __Colour is the caller's choice__, because a recorded file and a terminal
-- want different answers. A recorded file has to hold the same bytes every
-- time it is written, so a test asks for 'Plain'.
module Compiler.Report (Colour (..), report, reportAt) where

import Compiler.Types (Span (..), locateSpan, sourceFiles)
import Data.Char (isSpace)
import Data.List (dropWhileEnd, isSuffixOf)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Lazy qualified as TL
import Error.Diagnose
  ( Diagnostic,
    Marker (This, Where),
    Note (Note),
    Position (..),
    Report (Err),
    TabSize (TabSize),
    WithUnicode (WithUnicode),
    addFile,
    addReport,
    defaultStyle,
    prettyDiagnostic,
  )
import Prettyprinter (defaultLayoutOptions, layoutPretty, reAnnotate)
import Prettyprinter.Render.String (renderString)
import Prettyprinter.Render.Terminal (renderLazy)

-- | Whether the answer carries terminal escapes.
data Colour = Plain | Coloured
  deriving (Eq, Show)

-- | One message at one span. What almost every caller needs.
reportAt :: Colour -> Text -> Span -> String -> String
reportAt colour source at message = report colour source message [(at, "")] []

-- | A message, the spans it points at, and the notes under it.
--
-- The first span is where the error is, and every one after it is context.
-- A note goes under the whole thing, for what to do about it. A span with
-- no text of its own is underlined and left unlabelled.
report :: Colour -> Text -> String -> [(Span, String)] -> [String] -> String
report colour source message marked notes = unlabelled $ case colour of
  Plain -> renderString (layoutPretty defaultLayoutOptions document)
  Coloured -> TL.unpack (renderLazy (layoutPretty defaultLayoutOptions styled))
  where
    styled = reAnnotate defaultStyle document
    document = prettyDiagnostic WithUnicode (TabSize 2) diagnostic
    -- A message about a library's code points into the library. See
    -- 'joinSources'.
    files = sourceFiles fileName source
    diagnostic =
      addReport
        (foldl (\d (name, _, text) -> addFile d name (T.unpack text)) (mempty :: Diagnostic String) files)
        (Err Nothing message (zipWith marker [0 :: Int ..] marked) (map Note notes))
    marker index (at, said)
      | index == 0 = (located at, This said)
      | otherwise = (located at, Where said)
    located at = let (name, text, local) = locateSpan fileName source at in positionOf name text local

-- | Drop the arm under a span that has nothing to say, and every trailing
-- space with it.
--
-- A span with no text of its own is still underlined, because the underline
-- is what says which columns are wrong. The library draws an arm under every
-- underline, and an empty one is a line with a stub and no word after it.
unlabelled :: String -> String
unlabelled = unlines . map (dropWhileEnd isSpace) . filter (not . stub) . lines
  where
    -- An arm with a label ends in the label, so only an empty one ends here.
    stub line = arm `isSuffixOf` dropWhileEnd isSpace line
    arm = "\9584\9592"

-- | Where a span starts and ends, as a line and a column of each.
--
-- __The end is pulled back over whitespace__, because a parser takes the
-- offset after it has read past the space that follows a token. Left alone,
-- the span of a declaration reaches the line the next one starts on, and
-- every line between the two is marked.
--
-- An empty span marks nothing, so the end is then pushed on by one column.
-- That is what happens at the end of the input, where no token is left.
positionOf :: FilePath -> Text -> Span -> Position
positionOf name source (Span start end) =
  Position (lineColumn source from) (lineColumn source to) name
  where
    -- The end of the input is past the last character, and there is no line
    -- there to mark. Point at the last character there is instead.
    from = min start (max 0 (T.length written - 1))
    written = T.dropWhileEnd (== '\n') source
    tight = from + T.length (T.dropWhileEnd isSpace (slice from end source))
    to = min (T.length source) (max tight (from + 1))

slice :: Int -> Int -> Text -> Text
slice start end = T.take (end - start) . T.drop start

lineColumn :: Text -> Int -> (Int, Int)
lineColumn source at = (line, column)
  where
    prefix = T.take at source
    line = T.count "\n" prefix + 1
    column = T.length (T.takeWhileEnd (/= '\n') prefix) + 1

-- | The name every message shows. The compiler reads one file at a time.
fileName :: FilePath
fileName = "input"
