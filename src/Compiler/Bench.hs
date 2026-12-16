-- | Benches written beside the code: timing each one on Wasm, and saying
-- how its time grows with its size.
--
-- @bench "sum" n = perform equal { title: "sum", got: sum n, want: .. };@ is
-- a function of its size. Each bench is built into a module of its own, with
-- the file's bindings it can see, and run by the wasmtime the compiler links,
-- with no fuel, so nothing slows the code it times. @cbits/wasm_bench.c@
-- chooses the sizes: 1, then four times the last, each run five times, until
-- the best of a size takes 'target'. A size four times the last costs about
-- four times as much when the bench is linear, and sixteen when it is
-- quadratic, so the ratio of one size to the next says how it grows.
--
-- A check in a bench is what keeps its work. The optimiser drops what
-- nothing reads, so a bench whose answer no check reads can time nothing.
-- A check that fails stops the bench, and the reference machine runs that
-- size again, to say where the check is and what it compared.
--
-- The best time of each size is kept, by the file and the bench's title,
-- and the next run says how much faster or slower it is at the largest size
-- both have. The compiler is not in the key, since a change to the compiler
-- is one of the things a bench is there to measure.
module Compiler.Bench
  ( BenchRun (..),
    BenchEnd (..),
    runBenches,
    renderBenches,
    benchPassed,
  )
where

import Compiler.Cache (Cache, lookupCache, storeCache)
import Compiler.Test (Check (..), End (..), Prepared, TestRun (..), Verdict (..), benchModule, preparedTitle, renderRunsIn, runBenchAt)
import Compiler.Types
import Compiler.Unit (hashText)
import Control.Exception (evaluate)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as BC
import Data.ByteString.Lazy.Char8 qualified as L8
import Data.ByteString.Unsafe qualified as BU
import Data.List (intercalate)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.Encoding.Error qualified as TE
import Data.Word (Word64)
import Foreign.C.String (CString)
import Foreign.C.Types (CInt (..), CSize (..))
import Foreign.Marshal.Alloc (alloca)
import Foreign.Ptr (Ptr, castPtr, nullPtr)
import Foreign.Storable (peek)
import Numeric (showFFloat)
import System.Timeout (timeout)
import Text.Read (readMaybe)

-- Safe, since a bench runs for seconds, and the runtime goes on meanwhile.
foreign import ccall safe "handler_run_bench"
  c_run_bench :: CString -> CSize -> Word64 -> Word64 -> Ptr CString -> Ptr CSize -> IO CInt

foreign import ccall unsafe "handler_free_log"
  c_free_log :: CString -> IO ()

-- | How long the best run of a size takes before the bench stops growing.
target :: Word64
target = 100_000_000

-- | How long one run may take, in milliseconds, before it is stopped.
limitMs :: Word64
limitMs = 10_000

-- | How long building a bench's module may take, as for the tests.
buildSeconds :: Int
buildSeconds = 30

data BenchRun = BenchRun
  { benchTitle :: String,
    -- | What its size is called.
    benchSize :: String,
    -- | The best time of each size it ran, in nanoseconds, smallest first.
    benchTimes :: [(Int, Word64)],
    -- | What the last run kept had at each size, if one was kept.
    benchBefore :: M.Map Int Word64,
    -- | Whether any check ran. A bench with none may time nothing.
    benchChecked :: Bool,
    benchEnd :: BenchEnd
  }

data BenchEnd
  = -- | Its best time reached the target, or it reached the largest size.
    Grown
  | -- | A run at this size did not end in time.
    OutOfTime Int
  | -- | A check failed on Wasm at this size, with the titles of the checks
    -- that failed there, and the reference machine's run of that size.
    --
    -- The two can disagree: an int on Wasm is 32 bits, and on the
    -- reference machine it is not, so a bench that overflows fails on one.
    CheckFailed Int [Text] TestRun
  | -- | A run at this size trapped on Wasm, such as one that recursed
    -- deeper than the stack.
    Trapped Int
  | -- | It could not run on Wasm, and why.
    NotRun String

-- | Whether a bench ran to its end with no check failed.
benchPassed :: BenchRun -> Bool
benchPassed run = case benchEnd run of
  Grown -> True
  _ -> False

-- | Time every bench of a file, in order. Each comes with its declaration,
-- which says where it goes in the module, and the name of its size.
runBenches :: Cache -> FilePath -> Program Span -> [Prepared] -> IO [BenchRun]
runBenches cache path program prepared =
  traverse one (zip (filter isBench (pTests program)) prepared)
  where
    one (decl, ready) = do
      let title = preparedTitle ready
          key = hashText (unlines ["bench result", path, title])
      before <- maybe M.empty M.fromList . (>>= readMaybe . L8.unpack) <$> lookupCache cache key
      built <- timeout (buildSeconds * 1000000) (evaluate (forced (benchModule program decl)))
      case built of
        Nothing -> pure (BenchRun title (sizeName decl) [] before False (NotRun ("the module took more than " <> show buildSeconds <> " seconds to build")))
        Just (Left why) -> pure (BenchRun title (sizeName decl) [] before False (NotRun why))
        Just (Right wat) -> do
          (events, answer) <- runModule wat
          let times = best events
              checked = not (null [() | Reported _ _ <- events])
              failedAt = case break failure events of
                (earlier, _ : _) -> case [n | Began n <- earlier] of
                  [] -> Nothing
                  ns -> Just (last ns)
                _ -> Nothing
              lastBegun = case [n | Began n <- events] of
                [] -> 0
                ns -> last ns
              end = case (failedAt, answer) of
                (Just n, _) -> CheckFailed n [t | Reported False t <- events] (runBenchAt (sizeName decl) ready n)
                (_, Left why) -> NotRun why
                (_, Right OutOfTimeAnswer) -> OutOfTime lastBegun
                (_, Right TrappedAnswer) -> Trapped lastBegun
                (_, Right FinishedAnswer) -> Grown
          case end of
            Grown -> storeCache cache key (L8.pack (show times))
            _ -> pure ()
          pure (BenchRun title (sizeName decl) times before checked end)
    forced = \case
      Left why -> length why `seq` Left why
      Right bytes -> BS.length bytes `seq` Right bytes
    failure = \case
      Reported False _ -> True
      _ -> False
    sizeName decl = case exprBody (testBody decl) of
      Let _ _ (Expr _ (Lambda ((Identifier name, _) : _) _)) _ -> T.unpack name
      _ -> "n"

-- | The best time of each size, smallest size first.
best :: [Event] -> [(Int, Word64)]
best events = M.toAscList (M.fromListWith min (go Nothing events))
  where
    go _ [] = []
    go current (event : more) = case event of
      Began n -> go (Just n) more
      Took ns | Just n <- current -> (n, ns) : go Nothing more
      _ -> go current more

-- | What the module did, in order.
data Event = Began Int | Reported Bool Text | Took Word64

data Answer = FinishedAnswer | OutOfTimeAnswer | TrappedAnswer

runModule :: BS.ByteString -> IO ([Event], Either String Answer)
runModule wat =
  BU.unsafeUseAsCStringLen wat $ \(text, len) ->
    alloca $ \logOut ->
      alloca $ \lenOut -> do
        answer <- c_run_bench text (fromIntegral len) target limitMs logOut lenOut
        logPtr <- peek logOut
        logLen <- peek lenOut
        bytes <-
          if logPtr == nullPtr
            then pure BS.empty
            else BS.packCStringLen (castPtr logPtr, fromIntegral logLen)
        c_free_log logPtr
        pure $ case answer of
          0 -> (readLog bytes, Right FinishedAnswer)
          1 -> (readLog bytes, Right OutOfTimeAnswer)
          2 -> (readLog bytes, Right TrappedAnswer)
          _ -> ([], Left (BC.unpack bytes))

-- | The log: @S n@ for a run that began, @R ok length title@ for a check,
-- and @T ns@ for a run that ended, each on a line. A title is counted in
-- bytes, so it may hold anything.
readLog :: BS.ByteString -> [Event]
readLog bytes = case BC.uncons bytes of
  Just ('S', rest) -> number Began rest
  Just ('T', rest) -> number (Took . fromIntegral) rest
  Just ('R', rest) -> case BC.words (BC.takeWhile (/= '\n') (BC.drop 1 rest)) of
    (ok : count : _)
      | Just n <- fst <$> BC.readInt count ->
          let start = BC.length ok + BC.length count + 3
              title = BS.take n (BS.drop start rest)
           in Reported (ok == BC.pack "1") (TE.decodeUtf8With TE.lenientDecode title) : readLog (BS.drop (start + n + 1) rest)
    _ -> []
  _ -> []
  where
    number make rest =
      let (digits, after) = BC.break (== '\n') (BC.drop 1 rest)
       in maybe [] (\(n, _) -> make n : readLog (BC.drop 1 after)) (BC.readInt digits)

-- | Each bench, its last three sizes with the best time of each, how much
-- the time grew from the size before, and the change from the kept run.
renderBenches :: FilePath -> Text -> [BenchRun] -> String
renderBenches path source = unlines . concatMap one
  where
    one run =
      ("bench: " <> benchTitle run)
        : map (size run) (lastThree (withGrowth (benchTimes run)))
          <> ["  nothing checked, so the optimiser may have removed the work" | not (benchChecked run), benchPassed run]
          <> [ "  the largest size took less than " <> duration target <> ", so the work may not grow with " <> benchSize run <> ", or the optimiser removed it"
             | benchPassed run,
               benchChecked run,
               maybe True ((< target) . snd) (lastTime run)
             ]
          <> case benchEnd run of
            Grown -> []
            OutOfTime n -> ["  did not finish at " <> sizeName' run n <> " in " <> show (limitMs `div` 1000) <> " seconds"]
            CheckFailed n titles tested
              | runPassed tested ->
                  ("  fail on Wasm at " <> sizeName' run n <> ": " <> intercalate ", " (map T.unpack titles))
                    : ["  and the reference machine passed it, so look for an int past 32 bits"]
              | otherwise -> map ("  " <>) (lines (renderRunsIn path source [tested]))
            Trapped n -> ["  trapped on Wasm at " <> sizeName' run n]
            NotRun why -> ["  not run: " <> why]
    -- Only the largest size says what changed, so a run reads as one
    -- number against the last.
    size run (n, ns, grew) =
      trimEnd $
        "  "
          <> pad (labelWidth run) (sizeName' run n)
          <> pad 10 (duration ns)
          <> pad 8 (maybe "" (\g -> "×" <> showFFloat (Just 1) g "") grew)
          <> (if Just n == lastSize run then maybe "" (change ns) (M.lookup n (benchBefore run)) else "")
    trimEnd = reverse . dropWhile (== ' ') . reverse
    labelWidth run = 2 + maximum (0 : [length (sizeName' run n) | (n, _) <- benchTimes run])
    lastSize run = fst <$> lastTime run
    lastTime run = case benchTimes run of
      [] -> Nothing
      times -> Just (last times)
    sizeName' run n = benchSize run <> " = " <> show n
    change now was =
      let ratio = fromIntegral now / fromIntegral (max 1 was) :: Double
          percent = round (abs (ratio - 1) * 100) :: Int
       in "was " <> duration was <> if now == 0 || was == 0 then "" else ", " <> (if percent == 0 then "the same" else show percent <> "% " <> (if ratio < 1 then "faster" else "slower"))
    withGrowth times = zipWith (\prev (n, ns) -> (n, ns, fmap (\(_, p) -> fromIntegral ns / fromIntegral (max 1 p) :: Double) prev)) (Nothing : map Just times) times
    lastThree xs = drop (length xs - 3) xs
    pad n text = text <> replicate (n - length text) ' '

-- | A time, in the unit that keeps it between 1 and 1000.
duration :: Word64 -> String
duration ns
  | ns < 1_000 = show ns <> " ns"
  | ns < 1_000_000 = three (fromIntegral ns / 1e3) <> " µs"
  | ns < 1_000_000_000 = three (fromIntegral ns / 1e6) <> " ms"
  | otherwise = three (fromIntegral ns / 1e9) <> " s"
  where
    three :: Double -> String
    three x
      | x < 10 = showFFloat (Just 2) x ""
      | x < 100 = showFFloat (Just 1) x ""
      | otherwise = showFFloat (Just 0) x ""

-- | Whether every check of a run passed and it ran to the end.
runPassed :: TestRun -> Bool
runPassed tested =
  all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks tested)
    && case runEnd tested of
      Finished -> True
      _ -> False
