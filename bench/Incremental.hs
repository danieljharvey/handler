{-# LANGUAGE OverloadedStrings #-}

-- | How much work an edit costs, at each depth of a program of many files.
--
-- The program is made here. It is a stack of layers, each a file, and each
-- function in a layer names two in the layer below:
--
-- > export let f_2_0 x = f_1_0 x + (if x < 0 then f_1_1 x else 2);
--
-- The program is run with a positive @x@, so it calls only the first. A
-- run then costs one call for each layer, not two to the power of them,
-- and the time is the compiler's.
--
-- The entry file calls every function in the top layer, so a build reaches
-- every unit. Each edit is made to one function, @f_k_0@, in one layer:
--
-- * a comment above it, which changes no unit,
-- * its body, which changes the unit and not its type,
-- * its type, from @Int -> Int@ to @a -> Int@, which changes the unit and
--   its interface. Its callers still have @Int -> Int@, because each also
--   calls a function that needs an @Int@, so the change stops there.
--
-- Two things are timed.
--
-- * __Watch__: 'runCached' with the type cache from a run of the program
--   before the edit, which is what @--watch@ and the language server do.
--   "Checked" is how many units the typechecker did again: the keys the
--   cache has after the run that it did not have before.
-- * __Build__: the compiler, run as a process, building the WASI module with
--   the build cache on disk. The cache keeps a whole build, so any edit
--   to the code builds everything again. Only given @--compiler@.
--
-- > cabal run -v0 incremental -- --compiler $(cabal list-bin -v0 exe:compiler)
module Main (main) where

import Compiler.Load (linkCached)
import Compiler.Run (Input (..), Outcome (..), entrySource, render, runCached)
import Compiler.Typecheck (TypeCache, emptyTypeCache, typeCacheKeys)
import Control.Exception (evaluate)
import Control.Monad (forM, forM_, replicateM, unless)
import Data.List (sort)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as T
import GHC.Clock (getMonotonicTime)
import System.Environment (getArgs, getEnvironment)
import System.Exit (ExitCode (..), die)
import System.FilePath ((</>))
import System.IO (hFlush, stdout)
import System.IO.Temp (withSystemTempDirectory)
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)
import Text.Printf (printf)
import Text.Read (readMaybe)

data Options = Options
  { optLayers :: Int,
    optWidth :: Int,
    optReps :: Int,
    optCompiler :: Maybe FilePath
  }

options :: [String] -> Options -> Either String Options
options args opts = case args of
  [] -> Right opts
  "--layers" : n : rest | Just v <- readMaybe n -> options rest opts {optLayers = v}
  "--width" : n : rest | Just v <- readMaybe n -> options rest opts {optWidth = v}
  "--reps" : n : rest | Just v <- readMaybe n -> options rest opts {optReps = v}
  "--compiler" : path : rest -> options rest opts {optCompiler = Just path}
  other -> Left ("cannot read the arguments: " <> unwords other)

-- | What one function in the project is.
data Edit = Comment | Body | Interface
  deriving (Eq)

editName :: Edit -> String
editName = \case
  Comment -> "comment"
  Body -> "body"
  Interface -> "type"

-- | Where an edit goes: a layer, or the entry file, which is one past the
-- top layer.
data Change = Change Int Edit

-- | Every file of the project, with one change made, or none.
project :: Options -> Maybe Change -> M.Map FilePath Text
project opts change =
  M.fromList ((entryName, entry) : [(layerName k, layer k) | k <- [0 .. layers - 1]])
  where
    layers = optLayers opts
    width = optWidth opts
    top = layers - 1
    editAt k = case change of
      Just (Change at edit) | at == k -> Just edit
      _ -> Nothing
    layer k =
      T.concat $
        [importLine (k - 1) [0 .. width - 1] | k > 0]
          <> [comment | editAt k == Just Comment]
          <> [function k i (if i == 0 then editAt k else Nothing) | i <- [0 .. width - 1]]
    function k i edit =
      "export let " <> name k i <> " x = " <> body <> ";\n"
      where
        body = case edit of
          Just Interface -> number k
          Just Body -> plain <> " + 1000"
          _ -> plain
        plain
          | k == 0 = "x + " <> number i
          | otherwise =
              name (k - 1) i
                <> " x + (if x < 0 then "
                <> name (k - 1) ((i + 1) `mod` width)
                <> " x else "
                <> number k
                <> ")"
    entry =
      T.concat $
        [importLine top [0 .. width - 1], "\n"]
          <> [comment | editAt layers == Just Comment]
          <> [T.intercalate " + " [name top i <> " " <> argument | i <- [0 .. width - 1]], "\n"]
    argument = if editAt layers == Just Body then "2" else "1"
    importLine k is =
      "import \"./" <> T.pack (layerName k) <> "\" (" <> T.intercalate ", " (map (name k) is) <> ");\n"
    comment = "-- An edit that changes no code.\n"
    name k i = "f_" <> number k <> "_" <> number i
    number = T.pack . show

layerName :: Int -> FilePath
layerName k = "layer" <> show k <> ".hnd"

entryName :: FilePath
entryName = "main.hnd"

input :: Options -> Maybe Change -> Input
input opts change = Input entryName (project opts change)

-- | One run of the program, as @--watch@ makes it, timed. What it printed is
-- rendered, so the whole build is done inside the clock.
watchRun :: TypeCache -> Input -> IO (Double, TypeCache, Int, String)
watchRun cache given = do
  started <- getMonotonicTime
  let (outcome, cache', _) = runCached cache given
  shown <- evaluate (forceString (render (entrySource given) outcome))
  -- The stats 'runCached' gives count only the check of the whole program,
  -- which finds every library unit that linking checked. A key the cache
  -- did not have is a unit checked, wherever it was.
  misses <- evaluate (S.size (typeCacheKeys cache' `S.difference` typeCacheKeys cache))
  ended <- getMonotonicTime
  case outcome of
    Failed _ -> die ("the program failed:\n" <> shown)
    Succeeded _ _ -> pure (ended - started, cache', misses, shown)
{-# NOINLINE watchRun #-}

-- | Only reading, linking and checking the libraries, timed. This is the
-- first part of what 'watchRun' times.
linkRun :: TypeCache -> Input -> IO Double
linkRun cache given = do
  started <- getMonotonicTime
  case linkCached cache (inputFiles given) (inputEntry given) of
    Left _ -> die "the program would not link"
    Right (program, cache') -> do
      _ <- evaluate (length (show (fmap (const ()) program)))
      _ <- evaluate (S.size (typeCacheKeys cache'))
      pure ()
  ended <- getMonotonicTime
  pure (ended - started)
{-# NOINLINE linkRun #-}

forceString :: String -> String
forceString s = length s `seq` s

-- | The middle of the times, in milliseconds.
median :: [Double] -> Double
median times = sort times !! (length times `div` 2) * 1000

-- | Where the edits go: the bottom layer, the middle one, the top one and
-- the entry file, with what each is called.
levels :: Options -> [(String, Int)]
levels opts =
  [ ("layer 0 (bottom)", 0),
    ("layer " <> show middle <> " (middle)", middle),
    ("layer " <> show top <> " (top)", top),
    ("main.hnd (entry)", optLayers opts)
  ]
  where
    top = optLayers opts - 1
    middle = top `div` 2

editsAt :: Options -> Int -> [Edit]
editsAt opts k
  | k == optLayers opts = [Comment, Body]
  | otherwise = [Comment, Body, Interface]

-- | How many units the edit should check again, if a key holds only the
-- interface of what a unit names: none for a comment, the one unit for a
-- body, and for a type the unit and the two functions that call it. The
-- entry is checked on every run, and is not a unit the cache keeps, so it
-- is not counted.
expected :: Options -> Int -> Edit -> Int
expected opts k = \case
  _ | k == optLayers opts -> 0
  Comment -> 0
  Body -> 1
  Interface -> if k == optLayers opts - 1 then 1 else 3

watchTable :: Options -> IO ()
watchTable opts = do
  let reps = optReps opts
      base = input opts Nothing
  -- The first run of all fills the cache, and is not counted.
  (_, warm, _, answer) <- watchRun emptyTypeCache base
  cold <- replicateM reps (watchRun emptyTypeCache base)
  same <- replicateM reps (watchRun warm base)
  let units = checked cold
  printf "### Watch: the type cache in memory\n\n"
  printf "%d units. The program answers %s.\n\n" units (trim answer)
  coldLink <- replicateM reps (linkRun emptyTypeCache base)
  sameLink <- replicateM reps (linkRun warm base)
  putStrLn "| Edit | Checked | Expected | Link (ms) | Whole run (ms) |"
  putStrLn "| --- | ---: | ---: | ---: | ---: |"
  row "nothing cached" units units coldLink (map first cold)
  row "no edit" (checked same) 0 sameLink (map first same)
  forM_ (levels opts) $ \(label, k) ->
    forM_ (editsAt opts k) $ \edit -> do
      let edited = input opts (Just (Change k edit))
      runs <- replicateM reps (watchRun warm edited)
      links <- replicateM reps (linkRun warm edited)
      row (label <> ", " <> editName edit) (checked runs) (expected opts k edit) links (map first runs)
  putStrLn ""
  where
    first (t, _, _, _) = t
    -- Every run of one edit checks the same units, so the first says it.
    checked = \case
      (_, _, n, _) : _ -> n
      [] -> 0
    row :: String -> Int -> Int -> [Double] -> [Double] -> IO ()
    row label count want links times = do
      printf "| %s | %d | %d%s | %.1f | %.1f |\n" label count want (if count == want then "" else " ⚠" :: String) (median links) (median times)
      hFlush stdout
    trim = T.unpack . T.strip . T.pack

-- | Write the project to a folder, the edit made, and the files the edit
-- does not touch left as they are.
writeProject :: FilePath -> Options -> Maybe Change -> IO ()
writeProject dir opts change =
  forM_ (M.toList (project opts change)) $ \(path, text) -> T.writeFile (dir </> path) text

-- | One build by the compiler, timed, with the build cache in @cacheDir@.
buildOnce :: FilePath -> FilePath -> FilePath -> IO Double
buildOnce compiler dir cacheDir = do
  inherited <- getEnvironment
  let env = Just (("HANDLER_CACHE", cacheDir) : filter ((/= "HANDLER_CACHE") . fst) inherited)
  started <- getMonotonicTime
  (code, _, err) <- readCreateProcessWithExitCode (proc compiler [dir </> entryName]) {env = env} ""
  ended <- getMonotonicTime
  unless (code == ExitSuccess) (die ("the build failed:\n" <> err))
  pure (ended - started)

buildTable :: Options -> FilePath -> IO ()
buildTable opts compiler = do
  let reps = optReps opts
      -- Each time from a cache that holds the build before the edit, and
      -- nothing else.
      timed change = forM [1 .. reps] $ \_ -> withSystemTempDirectory "incremental" $ \dir -> do
        let cacheDir = dir </> "cache"
        writeProject dir opts Nothing
        _ <- buildOnce compiler dir cacheDir
        writeProject dir opts change
        buildOnce compiler dir cacheDir
  cold <- forM [1 .. reps] $ \_ -> withSystemTempDirectory "incremental" $ \dir -> do
    writeProject dir opts Nothing
    buildOnce compiler dir (dir </> "cache")
  printf "### Build: a process, with the build cache on disk\n\n"
  putStrLn "| Edit | Time (ms) |"
  putStrLn "| --- | ---: |"
  row "nothing cached" cold
  timed Nothing >>= row "no edit"
  forM_ (levels opts) $ \(label, k) ->
    forM_ (editsAt opts k) $ \edit ->
      timed (Just (Change k edit)) >>= row (label <> ", " <> editName edit)
  putStrLn ""
  where
    row :: String -> [Double] -> IO ()
    row label times = printf "| %s | %.1f |\n" label (median times) >> hFlush stdout

main :: IO ()
main = do
  args <- getArgs
  opts <- either die pure (options args (Options 8 25 5 Nothing))
  unless (optLayers opts >= 2 && optWidth opts >= 2) (die "a project needs two layers and two functions in each")
  unless (optReps opts >= 1) (die "there must be at least one run")
  printf
    "## Incremental compilation: %d layers of %d functions, the median of %d runs\n\n"
    (optLayers opts)
    (optWidth opts)
    (optReps opts)
  putStrLn "Each edit is made to f_k_0 in the layer named. ⚠ marks a count that is not the one expected.\n"
  watchTable opts
  mapM_ (buildTable opts) (optCompiler opts)
