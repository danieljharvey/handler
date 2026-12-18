-- | The command line.
--
-- > compiler <file.hnd>                 print the self-contained WASI module
-- > compiler --run <file.hnd>           run it on the reference machine
-- > compiler --watch <file.hnd>         run it again every time it changes
-- > compiler --format <file.hnd>        print the program as source again
-- > compiler --units <file.hnd>         print each unit and its hash
-- > compiler --test <file.hnd>          run the tests written in it
-- > compiler --bench <file.hnd>         time the benches written in it
-- > compiler --component <dir> <file>   write the pieces a component needs
-- > compiler --check <file.hnd>         every error and warning in it
--
-- A build, @--component@ and @--check@ print a warning, such as a binding
-- nothing reads, on standard error, and go on. With @--strict@ anywhere in
-- the arguments a warning fails them, the way an error does. See
-- "Compiler.Warn".
--
-- The second form writes @\<dir>/core.wat@ and @\<dir>/wit/program.wit@. Turn
-- them into a component with:
--
-- > wasm-tools parse core.wat -o core.wasm
-- > wasm-tools component embed wit --world program core.wasm -o embedded.wasm
-- > wasm-tools component new embedded.wasm -o component.wasm
module Main (main) where

import Compiler.Bench (benchPassed, renderBenches, runBenches)
import Compiler.Cache (Cache, buildKey, cached, compilerIdentity, openCache)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Diagnose (Analysis (..), Diagnostic (..), analyse)
import Compiler.Load (Linked (..), LoadError (..), link, linkEntryWritten, parseFile, readFiles, relabel, renderLoadError, tidy)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Machine.Types (MachineProgram)
import Compiler.Print (printProgram)
import Compiler.Run (Input (..), Outcome (..), RunError (..), emptyKept, entrySource, preparedBenches, preparedSuite, preparedSuiteCached, render, run, runKept)
import Compiler.Test (Check (..), End (..), Prepared, TestRun (..), Verdict (..), newCases, prepareTests, renderRunsIn, renderTestError, runTestsCachedWith)
import Compiler.TestReport (Tally (..), prettyFile, prettyFileBrief, prettyTotal, tally)
import Compiler.Trace (Field (..), Tracer, forced, openTracer, traced, tracedWith)
import Compiler.Typecheck
  ( CacheStats (..),
    Imported,
    TypeCache,
    emptyTypeCache,
    renderTypeError,
    typecheckCachedWith,
  )
import Compiler.Typecheck.Types (Type)
import Compiler.Types
  ( Effect (..),
    Identifier (..),
    Import,
    ImportItem,
    Program,
    Span (..),
    TyName (..),
    exprAnn,
    pBody,
    pDecls,
    pTypes,
    renderPositionIn,
    typeTable,
  )
import Compiler.Unit
  ( Ref (..),
    Unit (..),
    UnitBody (..),
    UnitHash,
    Units (..),
    hashText,
    renderHash,
    splitUnits,
    unitDefines,
    unitHashes,
  )
import Compiler.Utf8 (useUtf8)
import Compiler.Warn (Warning (..), warnings)
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule, wasiAnswers, yieldSignature)
import Compiler.Wasm.Wit (renderWitError, witWorld)
import Control.Concurrent (threadDelay)
import Control.Exception (SomeException, try)
import Control.Monad (foldM, forM, forM_, unless)
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy qualified as L
import Data.ByteString.Lazy.Char8 qualified as L8
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (isJust, isNothing)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import GHC.Clock (getMonotonicTime)
import Server (serve)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, listDirectory)
import System.Environment (getArgs, lookupEnv)
import System.Exit (die, exitFailure)
import System.FilePath (takeExtension, (</>))
import System.IO (hFlush, hIsTerminalDevice, hPutStrLn, stderr, stdout)
import Text.Read (readMaybe)

main :: IO ()
main = do
  useUtf8
  (strict, (cases, args)) <- fmap casesFrom . strictFrom <$> getArgs
  case args of
    -- The language server, over standard input and output. See "Server".
    ["--lsp"] -> serve >>= \code -> unless (code == 0) exitFailure
    [path] -> do
      tracer <- openTracer
      module' <- traced tracer "build" [("entry", FieldText path), ("output", FieldText "wasi")] $ do
        (input, program, linking) <- linkedFor tracer strict path
        key <- traced tracer "cache key" [] (keyFor "wasi" program >>= forced)
        cache <- openCache
        cachedTraced tracer "module" cache key $
          compile tracer input program linking $ \_ (_, answerType, _) machine ->
            case answerOf (typeTable (pTypes program)) answerType of
              Just answer
                | wasiAnswers (typeTable (pTypes program)) answer ->
                    traced tracer "emit" [] (forcedBytes (B.toLazyByteString (emitModule Wasi answer machine)))
              Just _ ->
                die "this module cannot say what the answer was. Build a component."
              Nothing -> die "the program answers with something wasm cannot carry"
      L.putStr module'
    ["--run", path] -> do
      input <- inputFor path
      putStr (renderIn path (entrySource input) (run input))
    -- A folder: the tests of every file in it, on every change to any.
    ["--watch", path] -> do
      folder <- doesDirectoryExist path
      if folder then watchFolder cases path else watch cases path
    -- A failed check, or a test that did not finish, fails the command, so
    -- a script can run the tests.
    --
    -- A test whose result was kept, and nothing it runs has changed since,
    -- is not run again. How many were is said on standard error, so what
    -- comes out is the same either way.
    --
    -- A folder is every file in it, and below it, each tested on its own.
    ["--test", path] -> do
      folder <- doesDirectoryExist path
      if folder
        then do
          ok <- testFolder cases path
          unless ok exitFailure
        else do
          input <- inputFor path
          let source = entrySource input
          case preparedSuite input of
            Left outcome -> do
              putStr (renderIn path source outcome)
              exitFailure
            Right (program, prepared) -> do
              (pretty, colour) <- display
              started <- getMonotonicTime
              (results, onWasm, note) <- testsKept cases program prepared
              ended <- getMonotonicTime
              let runs = map fst results
                  found = length (filter snd results)
              if pretty
                then do
                  putStr (prettyFile colour path source results note)
                  putStr (prettyTotal colour (tally runs onWasm found) (ended - started))
                else do
                  putStr (renderRunsIn path source runs)
                  plainCounts onWasm note
                  hPutStrLn stderr ("-- " <> show (length runs - found) <> " run, " <> show found <> " kept from before")
              unless (all passed runs) exitFailure
    -- Each bench, timed on Wasm. A check that fails, or a bench that cannot
    -- run, fails the command. See "Compiler.Bench".
    ["--bench", path] -> do
      input <- inputFor path
      let source = entrySource input
      case preparedBenches input of
        Left outcome -> do
          putStr (renderIn path source outcome)
          exitFailure
        Right (_, []) -> putStrLn "there are no benches in this file"
        Right (program, prepared) -> do
          cache <- openCache
          ran <- runBenches cache (tidy path) program prepared
          putStr (renderBenches path source ran)
          unless (all benchPassed ran) exitFailure
    -- Comments are not in the tree, so this drops them. See "Compiler.Print".
    -- Every error in the file, not only the first: what an editor shows.
    -- A syntax error skips its statement, and a type error does not stop
    -- the units after it. See "Compiler.Diagnose".
    --
    -- A warning comes after the errors, and fails the command only with
    -- @--strict@.
    ["--check", path] -> do
      files <- readFiles path
      let source = M.findWithDefault T.empty (tidy path) files
          (found, _) = analyse emptyTypeCache files path
          errors = analysisDiagnostics found
          warned = analysisWarnings found
      forM_ errors $ \(Diagnostic at message) ->
        putStrLn (renderPositionIn path source at <> ": " <> message)
      forM_ warned $ \(Diagnostic at message) ->
        putStrLn (renderPositionIn path source at <> ": warning: " <> message)
      unless (null errors && (not strict || null warned)) exitFailure
    ["--format", path] -> do
      input <- inputFor path
      let source = entrySource input
          written = M.findWithDefault mempty (inputEntry input) (inputFiles input)
      case parseFile (inputFiles input) (inputEntry input) of
        Left err -> die (relabel path (renderLoadError source err))
        Right program -> putStr (printProgram written program)
    -- What a library defines is shown under the name the whole program
    -- knows it by.
    ["--units", path] -> do
      input <- inputFor path
      case link (inputFiles input) (inputEntry input) of
        Left err -> die (relabel path (renderLoadError (entrySource input) err))
        Right program -> putStr (showUnits program)
    ["--component", dir, path] -> componentTo strict dir Nothing path
    ["--component", dir, "--yield", operation, path] -> componentTo strict dir (Just (T.pack operation)) path
    _ ->
      die
        "usage: compiler [--strict] [--run | --watch | --test | --bench | --check | --format | --units | --component <dir> [--yield <operation>]] <file.hnd>, or compiler --lsp"

-- | Test every file under a folder, each on its own, and say whether all of
-- it passed.
--
-- A file with no tests says nothing. A file that does not compile says
-- why, because it cannot be tested, and that fails the folder. Each place
-- is written with the file's path, since there is more than one file.
testFolder :: Int -> FilePath -> IO Bool
testFolder cases dir = do
  (pretty, colour) <- display
  started <- getMonotonicTime
  paths <- filesUnder dir
  -- One cache for the folder: a library several files import is checked
  -- for the first of them, and found for the rest.
  (_, backwards, _) <- foldM (one pretty colour (S.fromList (map tidy paths))) (emptyTypeCache, [], S.empty) paths
  ended <- getMonotonicTime
  let results = reverse backwards
  let total f = sum [f r | r <- results]
  if pretty
    then putStr (prettyTotal colour (mconcat [t | (_, _, _, t) <- results]) (ended - started))
    else
      hPutStrLn stderr $
        "-- "
          <> show (length paths)
          <> " files, "
          <> show (total (\(_, ran, _, _) -> ran))
          <> " run, "
          <> show (total (\(_, _, found, _) -> found))
          <> " kept from before"
  pure (and [ok | (ok, _, _, _) <- results])
  where
    -- A library that does not compile fails every file that imports it,
    -- and its error is the same in each. So it is shown in full once: where
    -- the library is in the folder, under its own name, and otherwise at the
    -- first file that imports it. Every other file that imports it gets a
    -- line that says so.
    one pretty colour inFolder (cache, done, shown) path = do
      input <- inputFor path
      let source = entrySource input
          (checked, cache') = preparedSuiteCached cache input
          heading = (if pretty then "🛑 " else "-- ") <> path
      (result, shown') <- case checked of
        Left (Failed (LoadFailed err))
          | Just library <- brokenLibrary err,
            S.member (tidy library) inFolder || S.member (tidy library) shown -> do
              putStrLn (heading <> "  imports " <> library <> ", which does not compile")
              pure ((False, 0, 0, mempty {failedCount = 1, fileCount = 1}), shown)
        Left outcome -> do
          putStr (heading <> "\n" <> relabel path (render source outcome))
          let shownNow = case outcome of
                Failed (LoadFailed err) | Just library <- brokenLibrary err -> S.insert (tidy library) shown
                _ -> shown
          pure ((False, 0, 0, mempty {failedCount = 1, fileCount = 1}), shownNow)
        Right (_, []) -> pure ((True, 0, 0, mempty), shown)
        Right (program, prepared) -> do
          (results, onWasm, note) <- testsKept cases program prepared
          let runs = map fst results
              found = length (filter snd results)
          if pretty
            then putStr (prettyFileBrief colour path source results note)
            else do
              plainCounts onWasm note
              putStr ("-- " <> path <> "\n" <> renderRunsIn path source runs)
          pure ((all passed runs, length runs - found, found, tally runs onWasm found), shown)
      hFlush stdout
      pure (cache', result : done, shown')

-- | The library a load error is in, when it is one that does not compile.
brokenLibrary :: LoadError -> Maybe FilePath
brokenLibrary = \case
  LibraryParse library _ _ -> Just library
  LibraryType library _ _ -> Just library
  _ -> Nothing

-- | Every @.hnd@ file under a folder, in order.
filesUnder :: FilePath -> IO [FilePath]
filesUnder dir = do
  entries <- sort <$> listDirectory dir
  concat
    <$> forM
      entries
      ( \entry -> do
          let path = dir </> entry
          folder <- doesDirectoryExist path
          if folder
            then filesUnder path
            else pure [path | takeExtension path == ".hnd"]
      )

-- | Test a folder again every time a file in it changes.
--
-- Every file is read each time and compared with what was tested last. The
-- results kept in the cache are what make that cheap: a test that passed
-- runs again only when something it runs has changed.
watchFolder :: Int -> FilePath -> IO ()
watchFolder cases dir = do
  clear <- clearer
  let snapshot = do
        paths <- filesUnder dir
        traverse (\path -> (,) path <$> try' (TIO.readFile path)) paths
      report = do
        clear
        (pretty, _) <- display
        putStrLn ((if pretty then "👀 " else "-- ") <> dir)
        _ <- try' (testFolder cases dir)
        hFlush stdout
      step previous = do
        threadDelay 200_000
        current <- snapshot
        if map (fmap (either (const Nothing) Just)) current == map (fmap (either (const Nothing) Just)) previous
          then step previous
          else report >> step current
  first <- snapshot
  report
  step first

-- | Run every test, taking what can be taken from the cache: each run with
-- whether it was kept, how many ran on Wasm, and why Wasm stopped if it
-- did.
testsKept :: Int -> Program Span -> [Prepared] -> IO ([(TestRun, Bool)], Int, Maybe String)
testsKept cases program prepared = do
  cache <- openCache
  compiler <- compilerIdentity
  runTestsCachedWith cases cache compiler program prepared

-- | How many ran on Wasm, and why it stopped if it did, in the plain form.
-- It goes to standard error, so what a run prints on standard output is
-- the same either way, and standard output is flushed first, so the two
-- never land in the middle of each other's lines.
plainCounts :: Int -> Maybe String -> IO ()
plainCounts onWasm note = do
  hFlush stdout
  hPutStrLn stderr ("-- " <> show onWasm <> " on wasm" <> maybe "" (": " <>) note)

-- | Whether results are for a person, and whether in colour. A terminal
-- gets marks and a line for each test; anything else gets the plain form,
-- a line for each check, which scripts and recorded files read. NO_COLOR
-- keeps the marks and drops the colour. See "Compiler.TestReport".
display :: IO (Bool, Bool)
display = do
  pretty <- hIsTerminalDevice stdout
  noColour <- isJust <$> lookupEnv "NO_COLOR"
  pure (pretty, pretty && not noColour)

-- | Whether every check of a test passed and it ran to the end.
passed :: TestRun -> Bool
passed tested =
  all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks tested)
    && case runEnd tested of
      Finished -> True
      _ -> False

-- | @--strict@, anywhere in the arguments: a warning fails the command. It
-- is taken out, and the rest are the command.
strictFrom :: [String] -> (Bool, [String])
strictFrom args = ("--strict" `elem` args, filter (/= "--strict") args)

-- | @--cases n@, anywhere in the arguments: how many new cases a property
-- runs each time, and how many it may list every one of. It is taken out,
-- and the rest are the command.
casesFrom :: [String] -> (Int, [String])
casesFrom = \case
  "--cases" : n : rest | Just cases <- readMaybe n, cases > 0 -> (cases, snd (casesFrom rest))
  arg : rest -> let (cases, more) = casesFrom rest in (cases, arg : more)
  [] -> (newCases, [])

-- | The file a build starts from, and every file it imports.
inputFor :: FilePath -> IO Input
inputFor path = Input (tidy path) <$> readFiles path

-- | One line for each unit: the start of its hash, what it binds, and what
-- it names. The entry point is last.
showUnits :: Program a -> String
showUnits program =
  unlines $
    zipWith line hashes (unitList units)
      <> [short entryHash <> "  entry" <> names (unitEntryUses units)]
  where
    units = splitUnits program
    (hashes, entryHash) = unitHashes units
    short = take 12 . renderHash
    line hash unit =
      short hash
        <> "  "
        <> unwords (kind (unitBody unit) : map refName (unitDefines (unitBody unit)))
        <> names (unitUses unit)
    kind = \case
      UnitTypes _ -> "type"
      UnitEffect _ -> "effect"
      UnitClass _ -> "class"
      UnitValue {} -> "let"
      UnitGroup _ -> "let rec"
    names uses
      | M.null uses = ""
      | otherwise = "  uses " <> unwords (map refName (M.keys uses))
    refName = \case
      RefValue (Identifier name) -> T.unpack name
      RefType (TyName name) -> T.unpack name
      RefEffect (Effect name) -> T.unpack name

-- | Run the file now, then run it again every time the text changes.
--
-- The file is read every 200ms and compared with the text that ran last.
-- That needs nothing outside base, and one small file costs nothing.
--
-- The text is compared, not the modification time, for two reasons. An
-- editor writes a file in more than one step, so a read can land on a
-- half-written file, and the writes that follow can carry the same time. A
-- save that changes nothing also runs nothing.
watch :: Int -> FilePath -> IO ()
watch cases path = do
  clear <- clearer
  let step previous cache = do
        threadDelay 200_000
        current <- inputFor path
        if inputFiles current == inputFiles previous
          then step previous cache
          else do
            clear
            cache' <- report cache current
            step current cache'
      -- The typecheck cache goes from one run to the next, so a unit nothing
      -- changed is not checked again. Every file the program imports is
      -- read each time, so an edit to any of them runs it again.
      report cache input
        | M.null (inputFiles input) = do
            putStrLn ("-- " <> path)
            putStrLn "there is no file to read there"
            hFlush stdout
            pure cache
        | otherwise = do
            -- A bad edit must not end the loop, and neither must a
            -- compiler that gives up on one. Report it and wait.
            let (outcome, cache', stats) = runKept cache input
            (pretty, colour) <- display
            putStrLn ((if pretty then "👀 " else "-- ") <> path <> maybe "" counted stats)
            printed <- try' $ do
              putStr (renderIn path (entrySource input) outcome)
              -- The tests run on every change too, after the program.
              case (outcome, preparedSuite input) of
                (Succeeded {}, Right (program, prepared@(_ : _))) -> do
                  started <- getMonotonicTime
                  (results, onWasm, note) <- testsKept cases program prepared
                  ended <- getMonotonicTime
                  let runs = map fst results
                      found = length (filter snd results)
                  if pretty
                    then do
                      putStr ("\n" <> prettyFile colour path (entrySource input) results note)
                      putStr (prettyTotal colour (tally runs onWasm found) (ended - started))
                    else do
                      plainCounts onWasm note
                      putStr ("-- tests\n" <> renderRunsIn path (entrySource input) runs)
                _ -> pure ()
            either (putStrLn . show) pure printed
            hFlush stdout
            pure (either (const cache) (const cache') printed)
      counted stats =
        "  ("
          <> show (cacheHits stats)
          <> " units from the cache, "
          <> show (cacheMisses stats)
          <> " checked)"
  first <- inputFor path
  cache <- report emptyKept first
  step first cache

-- | 'try' at the one type both callers here need.
try' :: IO a -> IO (Either SomeException a)
try' = try

-- | Clear the screen before each run, but only on a terminal.
--
-- Redirected output keeps every run, because there is nobody watching the
-- one on the screen.
clearer :: IO (IO ())
clearer = do
  terminal <- hIsTerminalDevice stdout
  pure (if terminal then putStr "\ESC[2J\ESC[H" else pure ())

-- | What a run gave. A failure names the entry file by its path; an answer
-- is the program's own text, and is left as it is.
renderIn :: FilePath -> Text -> Outcome -> String
renderIn path source = \case
  outcome@(Failed _) -> relabel path (render source outcome)
  outcome -> render source outcome

-- | Read, parse, typecheck and lower, then hand the pieces on.
--
-- The effect row of the entry point is what the world is built from, so it
-- travels with the program.
compile ::
  Tracer ->
  Input ->
  Program Span ->
  (TypeCache, Imported) ->
  (Text -> ([Import], Type, Program Span) -> MachineProgram -> IO a) ->
  IO a
compile tracer input program (linking, libraries) use = do
  let source = entrySource input
  -- What linking checked of each library is taken as it is, not checked
  -- or keyed again.
  let (checked, cache, _, _) = typecheckCachedWith libraries linking program
  (typed, answerType, imports) <- traced tracer "typecheck" [] (forced checked >>= orDie (renderTypeError source))
  _ <- traced tracer "tests" [] (forced (prepareTests cache program) >>= orDie (renderTestError source))
  core <- traced tracer "lower core" [] (forced (lowerProgram typed) >>= orDie show)
  machine <- traced tracer "lower machine" [] (forced (lowerMachine core) >>= orDie show)
  use source (imports, answerType, program) machine
  where
    orDie :: (e -> String) -> Either e b -> IO b
    orDie report = either (die . relabel (inputEntry input) . report) pure

-- | The files of a build, and them linked into one program. Each warning
-- for any file of the build, the entry and every library it imports, goes
-- to standard error, and with @--strict@ one stops the build.
linkedFor :: Tracer -> Bool -> FilePath -> IO (Input, Program Span, (TypeCache, Imported))
linkedFor tracer strict path = do
  input <- tracedWith tracer "read" [] (\i -> [("files", FieldInt (M.size (inputFiles i)))]) (inputFor path)
  let files = inputFiles input
      entry = inputEntry input
  -- The link checks each library, and its counts are forced here so that
  -- the check is counted in this span.
  linked <-
    tracedWith tracer "link" [] linkFields $
      forced (linkEntryWritten emptyTypeCache files entry) >>= \case
        Right (l, c) -> forced (cacheHits (linkedStats l) + cacheMisses (linkedStats l)) >> pure (Right (l, c))
        failed -> pure failed
  case linked of
    Left err -> die (relabel path (renderLoadError (entrySource input) err))
    Right (Linked {linkedProgram = program, linkedWritten = written, linkedImports = imports, linkedLibraries = libraries, linkedChecked = known}, checked) -> do
      let source = M.findWithDefault mempty entry files
          -- Each library as the link read it, for what it wrote and what
          -- it imports, so none is linked again.
          libraryFiles =
            [ (file, M.findWithDefault mempty file files, own, items)
            | (file, (own, items)) <- M.toList libraries
            ]
      warned <-
        tracedWith tracer "warnings" [] (\w -> [("warnings", FieldInt (length w))]) $ do
          cache <- openCache
          compiler <- compilerIdentity
          ours <- warningsKept cache compiler source written imports
          theirs <- forM libraryFiles $ \(file, text, own, items) -> map (file,text,) <$> warningsKept cache compiler text own items
          forced (let ws = [(path, source, w) | w <- ours] <> concat theirs in length ws `seq` ws)
      forM_ warned $ \(file, text, Warning at message) ->
        hPutStrLn stderr (renderPositionIn file text at <> ": warning: " <> message)
      if strict && not (null warned)
        then die ("--strict: " <> show (length warned) <> (if length warned == 1 then " warning" else " warnings") <> ", so nothing is built")
        else pure (input, program, (checked, known))

-- | A file's warnings, from the build cache when its text and what its
-- imports bring are as they were. Nothing else goes into them.
warningsKept :: Cache -> String -> Text -> Program Span -> [(ImportItem, Bool, [Text])] -> IO [Warning]
warningsKept cache compiler text own items = do
  let key = hashText (unlines ["warnings", compiler, show [map T.unpack brought | (_, _, brought) <- items], T.unpack text])
  kept <- cached cache key (pure (L8.pack (show [(spanStart at, spanEnd at, message) | Warning at message <- warnings text own items])))
  pure [Warning (Span from to) message | (from, to, message) <- read (L8.unpack kept)]

-- | The fields of the link's span: how many libraries it read, and how
-- many of their units it found in the typecheck cache.
linkFields :: Either LoadError (Linked, TypeCache) -> [(String, Field)]
linkFields = \case
  Left _ -> [("ok", FieldBool False)]
  Right (l, _) ->
    [ ("libraries", FieldInt (M.size (linkedLibraries l))),
      ("units_found", FieldInt (cacheHits (linkedStats l))),
      ("units_checked", FieldInt (cacheMisses (linkedStats l)))
    ]

-- | 'cached', in a span that says whether the build cache had it. On a
-- miss, the spans of the build are under this one.
cachedTraced :: Tracer -> String -> Cache -> UnitHash -> IO L.ByteString -> IO L.ByteString
cachedTraced tracer name cache key make =
  fmap fst . tracedWith tracer ("cache " <> name) [] (\(_, hit) -> [("hit", FieldBool hit)]) $ do
    missed <- newIORef False
    found <- cached cache key (writeIORef missed True >> make)
    hit <- not <$> readIORef missed
    pure (found, hit)

-- | A lazy bytestring, made in full.
forcedBytes :: L.ByteString -> IO L.ByteString
forcedBytes bytes = forced (L.length bytes) >> pure bytes

-- | The key a build of this program is kept under. Linking is all it needs,
-- so a build found under it skips the typechecker and everything after.
keyFor :: String -> Program Span -> IO UnitHash
keyFor output program = do
  compiler <- compilerIdentity
  pure (buildKey compiler output program)

-- | An action that runs at most once, however often it is asked for.
once :: IO a -> IO (IO a)
once action = do
  done <- newIORef Nothing
  pure $
    readIORef done >>= \case
      Just found -> pure found
      Nothing -> do
        made <- action
        writeIORef done (Just made)
        pure made

-- | The core module and the world, ready to write beside each other.
-- | Write the pieces a component needs: the core module and its world.
-- With an operation to yield, the host drives the program through @start@
-- and @resume@ (see 'Compiler.Wasm.Emit.yieldEntry').
componentTo :: Bool -> FilePath -> Maybe T.Text -> FilePath -> IO ()
componentTo strict dir yielding path = do
  -- A build that yields is another build, so it has its own key.
  let yieldKey = maybe "" ((" yielding " <>) . T.unpack) yielding
  tracer <- openTracer
  traced tracer "build" [("entry", FieldText path), ("output", FieldText "component")] $ do
    (input, program, linking) <- linkedFor tracer strict path
    cache <- openCache
    (coreKey, worldKey) <-
      traced tracer "cache key" [] $
        (,) <$> (keyFor ("component core" <> yieldKey) program >>= forced) <*> (keyFor ("component world" <> yieldKey) program >>= forced)
    -- The two come from one build. Whichever misses first makes both.
    pieces <- once (compile tracer input program linking (componentPieces tracer path yielding))
    core <- cachedTraced tracer "core" cache coreKey (fst <$> pieces)
    world <- cachedTraced tracer "world" cache worldKey (snd <$> pieces)
    traced tracer "write" [("bytes", FieldInt (fromIntegral (L.length core + L.length world)))] $ do
      createDirectoryIfMissing True (dir </> "wit")
      L.writeFile (dir </> "wit" </> "program.wit") world
      L.writeFile (dir </> "core.wat") core

componentPieces ::
  Tracer -> FilePath -> Maybe Text -> Text -> ([Import], Type, Program Span) -> MachineProgram -> IO (L.ByteString, L.ByteString)
componentPieces tracer path yielding source (imports, answerType, program) machine = do
  world <-
    traced tracer "wit" [] . (>>= either (die . renderWitError (renderPositionIn path source)) (\w -> forced (length w) >> pure w)) . forced $
      witWorld
        (exprAnn (pBody program))
        answerType
        (pTypes program)
        (pDecls program)
        imports
        yielding
  answer <-
    maybe (die "the program answers with something wasm cannot carry") pure $
      answerOf (typeTable (pTypes program)) answerType
  case yielding of
    Just name
      | isNothing (yieldSignature imports name machine) ->
          die ("the program does not perform " <> T.unpack name <> " outside every handler, so it cannot return to the host there")
    _ -> pure ()
  core <- traced tracer "emit" [] (forcedBytes (B.toLazyByteString (emitModule (Component imports yielding) answer machine)))
  pure (core, B.toLazyByteString (B.stringUtf8 world))
