-- | Test results the way a person reads them in a terminal: a line for each
-- test that passed, the details of one that did not, and a total at the
-- end, with colour and a mark for each.
--
-- 'Compiler.Test.renderRuns' stays the plain form, a line for each check,
-- which a recorded @tests.txt@ and a script read. This one is only for a
-- terminal, so it may change without changing either.
module Compiler.TestReport
  ( Tally (..),
    tally,
    prettyFile,
    prettyFileBrief,
    prettyTotal,
  )
where

import Compiler.Test (Check (..), End (..), TestRun (..), Verdict (..), stepBudget)
import Compiler.Types (renderPositionIn)
import Data.Text (Text)
import Numeric (showFFloat)

-- | What a run of tests came to.
data Tally = Tally
  { passedCount :: Int,
    failedCount :: Int,
    unfinishedCount :: Int,
    onWasmCount :: Int,
    keptCount :: Int,
    -- | Properties that made up new cases this run, which are never kept.
    exploredCount :: Int,
    fileCount :: Int
  }

instance Semigroup Tally where
  Tally a b c d e g f <> Tally a' b' c' d' e' g' f' = Tally (a + a') (b + b') (c + c') (d + d') (e + e') (g + g') (f + f')

instance Monoid Tally where
  mempty = Tally 0 0 0 0 0 0 0

-- | The tally of one file's runs, with how many ran on Wasm and how many
-- were kept from before.
tally :: [TestRun] -> Int -> Int -> Tally
tally runs onWasm kept =
  Tally
    { passedCount = length (filter ((== Passed) . outcome) runs),
      failedCount = length (filter ((== Failed) . outcome) runs),
      unfinishedCount = length (filter ((== Unfinished) . outcome) runs),
      onWasmCount = onWasm,
      keptCount = kept,
      exploredCount = length [() | run <- runs, outcome run == Passed, Just _ <- [runNewCases run]],
      fileCount = 1
    }

data Outcome = Passed | Failed | Unfinished
  deriving (Eq)

-- | A test passed when it ran to the end and every check passed. One that
-- checked nothing passed too: the plain form says so, and so does this.
outcome :: TestRun -> Outcome
outcome run = case runEnd run of
  Finished
    | all passes (runChecks run) -> Passed
    | otherwise -> Failed
  OutOfSteps -> Unfinished
  Stopped _ -> Failed

passes :: Check -> Bool
passes c = case checkVerdict c of
  Pass -> True
  Fail _ -> False

-- | One file's tests: its path, then every test, with the details of each
-- that did not pass, and why Wasm stopped if it did. Each test comes with
-- whether its result was kept from an earlier run rather than run now.
prettyFile :: Bool -> FilePath -> Text -> [(TestRun, Bool)] -> Maybe String -> String
prettyFile colour path source runs note =
  unlines (heading : concatMap (uncurry (test colour path source)) runs <> noteLines colour note)
  where
    heading = paint colour bold ("📄 " <> path)

-- | One file in a folder: a single line when every test passed, and the
-- tests that did not, in full, when one did not.
prettyFileBrief :: Bool -> FilePath -> Text -> [(TestRun, Bool)] -> Maybe String -> String
prettyFileBrief colour path source runs note
  | all ((== Passed) . outcome . fst) runs =
      unlines (("✅ " <> path <> "  " <> paint colour dim (count (length runs) "test" <> cachedOf runs)) : noteLines colour note)
  | otherwise =
      unlines
        ( paint colour bold ("📄 " <> path)
            : concatMap (uncurry (test colour path source)) failing
            <> [paint colour dim ("  ✅ " <> count passing "more test" <> " passed" <> cachedOf (filter ((== Passed) . outcome . fst) runs)) | passing > 0]
            <> noteLines colour note
        )
  where
    failing = filter ((/= Passed) . outcome . fst) runs
    passing = length runs - length failing
    -- How many came from the cache, and how many were properties that
    -- made up new cases, which never can.
    cachedOf rs = cached rs <> explored rs
    cached rs = case length (filter snd rs) of
      0 -> ""
      n
        | n == length rs -> "  💨"
        | otherwise -> "  💨 " <> show n
    explored rs = case length [() | (run, _) <- rs, Just _ <- [runNewCases run]] of
      0 -> ""
      n -> "  🎲 " <> show n

-- | The lines of one test. Only a test that passed can have been kept, so
-- only its line can say it was cached: 💨, since it came at once.
test :: Bool -> FilePath -> Text -> TestRun -> Bool -> [String]
test colour path source run cached = case outcome run of
  Passed
    | null (runChecks run) -> ["  🫥 " <> runTitle run <> "  " <> paint colour dim ("nothing checked" <> kept)]
    | otherwise -> ["  ✅ " <> runTitle run <> "  " <> paint colour dim (count (length (runChecks run)) "check" <> kept)]
  Unfinished ->
    ("  ⏳ " <> paint colour yellow (runTitle run) <> "  " <> paint colour dim ("did not finish in " <> withCommas stepBudget <> " steps"))
      : arguments
  Failed ->
    ("  ❌ " <> paint colour (bold <> red) (runTitle run))
      : concatMap check (runChecks run)
      <> stopped
      <> (if any (not . passes) (runChecks run) then [] else arguments)
  where
    kept
      | cached = "  💨"
      | Just n <- runNewCases run = "  🎲 " <> count n "new case"
      | otherwise = ""
    check c = case checkVerdict c of
      Pass -> ["      " <> paint colour green "✓ " <> paint colour dim (checkTitle c)]
      Fail shown ->
        ("      " <> paint colour red "✗ " <> checkTitle c <> "  " <> paint colour dim (renderPositionIn path source (checkAt c)))
          : arguments
          <> maybe
            []
            ( \(got, want) ->
                [ "          " <> paint colour dim "got   " <> paint colour red got,
                  "          " <> paint colour dim "want  " <> paint colour green want
                ]
            )
            shown
    stopped = case runEnd run of
      Stopped why -> ["      💥 " <> paint colour red ("stopped: " <> why)]
      _ -> []
    -- The arguments of a property's smallest failing case.
    arguments =
      [ "          🎲 " <> paint colour cyan (unwords' [name <> " = " <> value | (name, value) <- runArguments run])
      | not (null (runArguments run))
      ]
    unwords' = foldr1 (\a b -> a <> ", " <> b)

-- | Why Wasm stopped, when it did.
noteLines :: Bool -> Maybe String -> [String]
noteLines colour = maybe [] (\why -> ["  🐢 " <> paint colour dim why])

-- | The total, with how long it took in seconds.
prettyTotal :: Bool -> Tally -> Double -> String
prettyTotal colour t seconds =
  unlines
    [ "",
      foldr1 (\a b -> a <> "   " <> b)
        ( [lead]
            <> [paint colour green ("✅ " <> show (passedCount t) <> " passed")]
            <> [paint colour red ("❌ " <> show (failedCount t) <> " failed") | failedCount t > 0]
            <> [paint colour yellow ("⏳ " <> show (unfinishedCount t) <> " did not finish") | unfinishedCount t > 0]
            <> [paint colour dim "·"]
            <> [paint colour dim ("⚡ " <> show (onWasmCount t) <> " on wasm")]
            <> [paint colour dim ("💨 " <> show (keptCount t) <> " cached") | keptCount t > 0]
            <> [paint colour dim ("🎲 " <> count (exploredCount t) "property" <> " explored") | exploredCount t > 0]
            <> [paint colour dim ("📁 " <> count (fileCount t) "file") | fileCount t > 1]
            <> [paint colour dim ("⏱️  " <> showFFloat (Just 2) seconds "s")]
        )
    ]
  where
    lead
      | failedCount t + unfinishedCount t > 0 = "💥"
      | otherwise = "🎉"

count :: Int -> String -> String
count 1 thing = "1 " <> thing
count n "property" = show n <> " properties"
count n thing = show n <> " " <> thing <> "s"

withCommas :: Int -> String
withCommas = reverse . go . reverse . show
  where
    go (a : b : c : rest@(_ : _)) = a : b : c : ',' : go rest
    go rest = rest

-------------------------------------------------------------------------------
-- colour
-------------------------------------------------------------------------------

-- | Text in the styles given, or as it is when there is no colour. Styles
-- join with @<>@: @bold <> red@.
paint :: Bool -> [String] -> String -> String
paint colour codes text
  | colour && not (null codes) = "\ESC[" <> foldr1 (\a b -> a <> ";" <> b) codes <> "m" <> text <> "\ESC[0m"
  | otherwise = text

bold, dim, red, green, yellow, cyan :: [String]
bold = ["1"]
dim = ["2"]
red = ["31"]
green = ["32"]
yellow = ["33"]
cyan = ["36"]
