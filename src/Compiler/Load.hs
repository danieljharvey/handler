{-# LANGUAGE OverloadedStrings #-}

-- | Files, and what one imports from another.
--
-- A build starts from one file and reads every file it imports. Each file is
-- checked in its own scope: what it declares and binds, and what it imports,
-- under the names it imports them as. Then the files become one program, and
-- the rest of the compiler never knows there were several.
--
-- What a library defines is renamed for that program, after the hash of the
-- unit that defines it: @list@ becomes @list#acc04cea51f2b7d3@. The source cannot
-- write a @#@, so the name never meets one another file wrote, and a binder
-- in the importing file cannot capture it. Two files that declare the same
-- thing give it the same hash, so it is one thing. See "Files, and what one
-- may import" in the roadmap.
module Compiler.Load
  ( Files,
    LoadError (..),
    ImportError (..),
    link,
    linkAny,
    linkCached,
    linkAnyCached,
    linkWritten,
    linkEntryWritten,
    linkEntryKept,
    linkWrittenKept,
    Visit,
    Linked (..),
    parseFile,
    readFiles,
    importPath,
    renderLoadError,
    importMessage,
    importSpan,
    relabel,
    tidy,
    joinedSource,
  )
where

import Compiler.Report (Colour (Plain), reportAt)
import Compiler.Typecheck (CacheStats (..), Imported (..), TypeCache, checkedOnly, emptyTypeCache, renderTypeError, typecheckCachedWith, unionTypeCache)
import Compiler.Typecheck.Types (TypeError)
import Compiler.Types
import Compiler.Unit
  ( Ref (..),
    Unit (..),
    UnitHash,
    UnitId (..),
    Units (..),
    freeVars,
    hashText,
    renderHash,
    splitUnits,
    unitDefines,
    unitHashes,
  )
import Control.Exception (IOException, try)
import Control.Monad (foldM, unless, when)
import Crypto.Hash.SHA256 qualified as SHA256
import Data.ByteString qualified as BS
import Data.Char (isDigit)
import Data.List (isPrefixOf, mapAccumL, nub, sortOn, stripPrefix)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.IO qualified as TIO
import Parser (Known (..), ParseError (..), builtinClasses, builtinInstances, parseImports, parseSyntax, renderParseError, resolve)
import System.FilePath (joinPath, makeRelative, splitDirectories, takeDirectory, (</>))

-- | Every file a build may read, by its path. A path is relative to where
-- the build is run, with no @.@ and no @..@ it does not need.
type Files = M.Map FilePath Text

data LoadError
  = -- | The file the build starts from would not parse or resolve. This is
    -- the same error a program with no imports gives.
    EntryFailed ParseError
  | -- | An import is wrong. What to call the file it is written in, and that
    -- file's text.
    ImportFailed String Text ImportError
  | -- | A library would not parse, resolve or typecheck on its own.
    LibraryParse FilePath Text ParseError
  | LibraryType FilePath Text TypeError
  deriving (Show)

data ImportError
  = NoSuchFile Span FilePath
  | -- | The files, from the one that imports first, back round to it.
    ImportCycle Span [FilePath]
  | -- | The file has nothing by that name.
    NotDefined Span (Maybe ImportKind) Text FilePath
  | -- | The file has something by that name, and does not export it.
    NotExported Span Text FilePath
  | -- | Two things in one file's scope have one name.
    NamedTwice Span Text
  | -- | A library runs something, where it should only bind: a binding
    -- that performs when it is bound.
    LibraryRuns Span
  | -- | A library binds main, which only the file a build starts from runs.
    LibraryHasMain Span
  | -- | A library binding calls a function that performs: where the first
    -- binding that calls is, and an effect the library performs.
    LibraryPerforms Span Text
  | -- | The file a build starts from binds no main to run.
    NoEntry Span
  | -- | A case the file uses and does not import, which a file it imports
    -- from defines: the case, its type, and the file.
    CaseNotImported Span Text Text FilePath
  | -- | A name a signature uses as a type variable, which is a type that a
    -- file it imports from defines: the name, and the file.
    TypeNotImported Span Text FilePath
  deriving (Eq, Show)

-------------------------------------------------------------------------------
-- reading
-------------------------------------------------------------------------------

-- | Read a file and every file it imports, however deep.
--
-- A file that is not there, or whose imports do not parse, is left out.
-- 'link' says what is wrong with it, where the import is written.
readFiles :: FilePath -> IO Files
readFiles entry = go mempty [tidy entry]
  where
    go done [] = pure done
    go done (path : more)
      | M.member path done = go done more
      | otherwise = do
          read' <- try (TIO.readFile path) :: IO (Either IOException Text)
          case read' of
            Left _ -> go done more
            Right source ->
              let next = either (const []) (map (importPath path . idPath)) (parseImports source)
               in go (M.insert path source done) (next <> more)

-- | Where an import points, from the file it is written in.
importPath :: FilePath -> String -> FilePath
importPath from written = tidy (takeDirectory from </> written)

-- | A path with no @.@, and a @..@ only where nothing before it can take it.
tidy :: FilePath -> FilePath
tidy path = case foldl step [] (splitDirectories path) of
  [] -> "."
  kept -> joinPath (reverse kept)
  where
    step kept "." = kept
    step (previous : kept) ".."
      | previous /= ".." = kept
    step kept part = part : kept

-------------------------------------------------------------------------------
-- what a file gives the files that import it
-------------------------------------------------------------------------------

-- | One thing a file defines, under the name the whole program knows it by.
data Export
  = ExType TyName
  | -- | A case, and whether it carries nothing, which the parser has to know.
    ExCase Label Bool
  | ExEffect Effect
  | ExOperation Operation
  | ExValue Identifier
  deriving (Eq, Ord, Show)

-- | The namespace a name is unique in.
data Space = TypeSpace | CaseSpace | EffectSpace | OperationSpace | ValueSpace
  deriving (Eq, Ord, Show)

-- | The namespace an import item says it means.
kindSpace :: ImportKind -> Space
kindSpace = \case
  KindType -> TypeSpace
  KindEffect -> EffectSpace
  KindOperation -> OperationSpace
  KindValue -> ValueSpace

kindNoun :: ImportKind -> String
kindNoun = \case
  KindType -> "type"
  KindEffect -> "effect"
  KindOperation -> "operation"
  KindValue -> "binding"

spaceOf :: Export -> Space
spaceOf = \case
  ExType _ -> TypeSpace
  ExCase _ _ -> CaseSpace
  ExEffect _ -> EffectSpace
  ExOperation _ -> OperationSpace
  ExValue _ -> ValueSpace

-- | A top-level binding of a library, renamed for the whole program.
data Value
  = ValueLet Identifier (Maybe Ty) (Expr Span)
  | ValueGroup [RecBinding (Expr Span)]

-- | Where the spans of a file's code start when it is a library: a number
-- from the hash of its path, so it is the same in every build. Each file has
-- 2^32 offsets of its own, and a clash of two would only make a message
-- name the wrong one.
fileBase :: FilePath -> Int
fileBase path = (1 + fromIntegral word `mod` 2 ^ (30 :: Int)) * 2 ^ (32 :: Int)
  where
    word = BS.foldl' (\n byte -> n * 256 + fromIntegral byte) (0 :: Integer) (BS.take 4 (SHA256.hash (TE.encodeUtf8 (T.pack path))))

-- | A file's code with every span moved on by its base. Its declarations
-- too, because resolve points at those.
moveProgram :: Int -> Program Span -> Program Span
moveProgram by program =
  (move <$> program)
    { pTypes = [t {tdSpan = move (tdSpan t), tdDefaults = [(f, move <$> e) | (f, e) <- tdDefaults t]} | t <- pTypes program],
      pDecls =
        [ d {edSpan = move (edSpan d), edOps = [o {opSpan = move (opSpan o)} | o <- edOps d]}
        | d <- pDecls program
        ],
      pClasses =
        [ c {cdSpan = move (cdSpan c), cdMethods = [m {msSpan = move (msSpan m)} | m <- cdMethods c]}
        | c <- pClasses program
        ],
      pInstances = [i {inSpan = move (inSpan i)} | i <- pInstances program],
      pTests = [t {testSpan = move (testSpan t), testBody = move <$> testBody t} | t <- pTests program]
    }
  where
    move (Span start end) = Span (start + by) (end + by)

-- | The text a build's messages are rendered against: the file it starts
-- from, then every file it reads at its base. See 'joinSources'.
joinedSource :: Files -> FilePath -> Text
joinedSource files entry =
  joinSources
    (M.findWithDefault mempty entry files)
    [(path, fileBase path, text) | (path, text) <- M.toList files, path /= entry]

valueNames :: Value -> [Identifier]
valueNames = \case
  ValueLet name _ _ -> [name]
  ValueGroup group -> map rbName group

-- The binding starts where its own code does. A cache key measures a unit
-- from where it starts, so a library's binding has the same key round any
-- program it is put in.
wrapValue :: Value -> Expr Span -> Expr Span
wrapValue value rest = case value of
  ValueLet name said bound -> Expr (from [bound]) (Let name said bound rest)
  ValueGroup group -> Expr (from (map rbBody group)) (LetRec group rest)
  where
    from code = case code of
      (first : _) -> Span (spanStart (exprAnn first)) (spanEnd (exprAnn rest))
      [] -> exprAnn rest

-- | A library, checked, with everything it needs to be part of a program.
data Module = Module
  { -- | What it defines, by the names it wrote. A name can be in several
    -- namespaces at once.
    modExports :: M.Map Text [Export],
    -- | What it imports, by the names it imports them as. A file that
    -- imports from this one may import these too, so a file can gather what
    -- others define and pass it on. A name means one thing in a file, so
    -- these never clash with what it defines.
    --
    -- Only what it imports with @export import@ is here.
    modReexports :: M.Map Text [Export],
    -- | What it defines and does not export, in each namespace, by the
    -- names it wrote, for the message when a file imports one.
    modPrivate :: S.Set (Space, Text),
    -- | Its declarations and those of everything it imports, renamed.
    modTypes :: [TypeDecl],
    modEffects :: [EffectDecl],
    -- | Its classes and those of everything it imports, renamed.
    modClasses :: [ClassDecl],
    -- | Its instances and those of everything it imports, renamed. An
    -- instance's methods are bindings in the 'modValues' of the file that
    -- declares it, so every instance below a file is in scope in it,
    -- whether or not it imports the class or the type by name.
    modInstances :: [InstanceDecl],
    -- | Its own bindings, renamed, each after everything it names. Those of
    -- what it imports are in their own files' modules: see 'doneOrder'.
    modValues :: [Value]
  }

-------------------------------------------------------------------------------
-- linking
-------------------------------------------------------------------------------

-- | The program a build starts from, with every file it imports made part
-- of it.
link :: Files -> FilePath -> Either LoadError (Program Span)
link files entry = fst <$> linkCached emptyTypeCache files entry

-- | 'link', taking what it can of each library's typecheck from a cache, and
-- giving it back with what the build added, so the entry and the next
-- build start from it.
linkCached :: TypeCache -> Files -> FilePath -> Either LoadError (Program Span, TypeCache)
linkCached cache files entry = do
  (Linked program _ _ _ _ _ _ _, cache') <- linkEntryWritten cache files entry
  pure (program, cache')

-- | The same for a file that may be a library, with no expression to run.
-- Testing one needs everything 'link' gives except that.
linkAny :: Files -> FilePath -> Either LoadError (Program Span)
linkAny files entry = fst <$> linkAnyCached emptyTypeCache files entry

linkAnyCached :: TypeCache -> Files -> FilePath -> Either LoadError (Program Span, TypeCache)
linkAnyCached cache files entry = do
  (done, program, _, _) <- visitAs Printed files (tidy entry) [] (startFrom cache)
  pure (program, doneCache done)

-- | A file linked the way 'linkAnyCached' links it, with what an editor
-- also wants to know of it.
data Linked = Linked
  { -- | The program, every file it imports made part of it.
    linkedProgram :: Program Span,
    -- | The file's own tree, as it was written: see 'parseFile'.
    linkedWritten :: Program Span,
    -- | Each import item, whether it is written @export import@, and the
    -- name of each thing it brings, as the file writes it. See
    -- "Compiler.Warn", which asks which of them the file uses.
    linkedImports :: [(ImportItem, Bool, [Text])],
    -- | The same two for every other file the link read, by its path, so a
    -- build can warn about each without linking it again.
    linkedLibraries :: M.Map FilePath (Program Span, [(ImportItem, Bool, [Text])]),
    -- | Each library value as its file's check left it, for the check of
    -- the whole program, which then does not key it again.
    linkedChecked :: Imported,
    -- | The entries the libraries' checks used, which the check of the
    -- whole program does not look up, and which the next build needs.
    linkedUsed :: TypeCache,
    -- | How many units the libraries' checks found, and how many they did.
    linkedStats :: CacheStats,
    -- | Each library as this link visited it, for 'linkEntryKept' next time.
    linkedVisits :: M.Map FilePath Visit
  }

-- | 'linkAnyCached', and the file as it was written, and what each of its
-- import items brings.
linkWritten :: TypeCache -> Files -> FilePath -> Either LoadError (Linked, TypeCache)
linkWritten = linkWrittenKept mempty

-- | 'linkWritten', taking as it is each library the link before visited,
-- when nothing it read has changed. See 'linkedVisits'.
linkWrittenKept :: M.Map FilePath Visit -> TypeCache -> Files -> FilePath -> Either LoadError (Linked, TypeCache)
linkWrittenKept visits cache files entry = do
  (done, program, written, items) <- visitAs Printed files (tidy entry) [] (startKept visits cache)
  pure (Linked program written items (doneWritten done) (checkedOnly (doneImported done)) (doneUsed done) (doneStats done) (doneVisited done), doneCache done)

-- | The same for the file a build starts from: 'linkCached', and what
-- 'linkWritten' adds.
linkEntryWritten :: TypeCache -> Files -> FilePath -> Either LoadError (Linked, TypeCache)
linkEntryWritten = linkEntryKept mempty

-- | 'linkEntryWritten', taking as it is each library the link before
-- visited, when nothing it read has changed. See 'linkedVisits'.
linkEntryKept :: M.Map FilePath Visit -> TypeCache -> Files -> FilePath -> Either LoadError (Linked, TypeCache)
linkEntryKept visits cache files entry = do
  (done, program, written, items) <- visitAs Entry files (tidy entry) [] (startKept visits cache)
  pure (Linked program written items (doneWritten done) (checkedOnly (doneImported done)) (doneUsed done) (doneStats done) (doneVisited done), doneCache done)

-- | A file's own tree, as it was written: the imports still imports, and
-- nothing renamed. This is what the printer wants, and the parser has to
-- know what the file imports to read it at all.
parseFile :: Files -> FilePath -> Either LoadError (Program Span)
--
-- The file still has to resolve, with what it imports, the way a program
-- with no imports had to before it could be printed. A case laid out on
-- purpose to fail is then left as it is.
parseFile files path = do
  (_, _, written, _) <- visitAs Printed files (tidy path) [] (startFrom emptyTypeCache)
  pure written

-- | What a file is being read for.
data Role
  = -- | The file a build starts from. It ends in what it runs.
    Entry
  | -- | A file another imports. It binds and runs nothing, and it has to
    -- typecheck on its own.
    Library
  | -- | A file to print. It may be either, so neither is asked of it.
    Printed
  deriving (Eq)

-- | The files already visited, and what typechecking them has learned. A
-- unit of a library is the same in every file that imports it, so it is
-- checked once in a build and found in the cache after that.
data Done = Done
  { doneModules :: M.Map FilePath Module,
    doneCache :: TypeCache,
    -- | What checking the libraries found in the cache, and what it checked.
    doneStats :: CacheStats,
    -- | The scheme and the interface of every value the libraries define,
    -- for the next library's check. Each has a name no other value has, so
    -- one map holds them all.
    doneImported :: Imported,
    -- | The libraries, the last visited first. A file is visited after
    -- everything it imports, so this reversed is an order in which each
    -- value comes after everything it names.
    doneOrder :: [FilePath],
    -- | Each library as it was written, and what each of its import items
    -- brings. See 'linkedLibraries'.
    doneWritten :: M.Map FilePath (Program Span, [(ImportItem, Bool, [Text])]),
    -- | Only the entries the libraries' checks used. 'doneCache' has those
    -- and every entry it started with.
    doneUsed :: TypeCache,
    -- | Each library's own values, as its check resolved them.
    doneValues :: M.Map FilePath [Value],
    -- | Each library as the build before visited it, to be taken as it is
    -- when nothing it read has changed.
    doneVisits :: M.Map FilePath Visit,
    -- | Each library as this build visited it, for the build after.
    doneVisited :: M.Map FilePath Visit
  }

-- | No file visited yet.
startFrom :: TypeCache -> Done
startFrom = startKept mempty

-- | No file visited yet, with what the build before visited.
startKept :: M.Map FilePath Visit -> TypeCache -> Done
startKept visits cache = Done mempty cache (CacheStats 0 0) mempty [] mempty emptyTypeCache mempty visits mempty

-- | What visiting a library made, kept for the next build. Its key is of
-- everything the visit read, so one with the same key would make the same.
data Visit = Visit
  { visitKey :: UnitHash,
    -- | What a file that imports this one reads of it, and of everything
    -- below it. A body edit changes none of it.
    visitInterface :: UnitHash,
    visitModule :: Module,
    visitOwn :: Imported,
    visitValues :: [Value],
    visitWritten :: Program Span,
    visitItems :: [(ImportItem, Bool, [Text])],
    -- | The type cache's entries for its units.
    visitUsed :: TypeCache,
    -- | How many units its check walked.
    visitUnits :: Int
  }

-- | A library's visit, made now or kept from before, put into what the
-- build has done so far.
record :: FilePath -> Visit -> CacheStats -> Done -> Done
record path v stats done =
  done
    { doneModules = M.insert path (visitModule v) (doneModules done),
      doneCache = unionTypeCache (visitUsed v) (doneCache done),
      doneStats = CacheStats (cacheHits (doneStats done) + cacheHits stats) (cacheMisses (doneStats done) + cacheMisses stats),
      doneImported = doneImported done <> visitOwn v,
      doneOrder = path : doneOrder done,
      doneWritten = M.insert path (visitWritten v, visitItems v) (doneWritten done),
      doneUsed = unionTypeCache (visitUsed v) (doneUsed done),
      doneValues = M.insert path (visitValues v) (doneValues done),
      doneVisited = M.insert path v (doneVisited done)
    }

-- | Check one file, after every file it imports, and give back what it
-- defines. The entry gives back its program instead.
visit :: Files -> FilePath -> [FilePath] -> Done -> Either LoadError (Done, Program Span)
visit files path stack done = do
  (done', resolved, _, _) <- visitAs (if null stack then Entry else Library) files path stack done
  pure (done', resolved)

-- | The same, and the file as it was written as well, and each of its
-- import items with what it brings: see 'linkedImports'.
visitAs :: Role -> Files -> FilePath -> [FilePath] -> Done -> Either LoadError (Done, Program Span, Program Span, [(ImportItem, Bool, [Text])])
visitAs role files path stack done = do
  let source = M.findWithDefault mempty path files
      isEntry = role /= Library
      parseFailed
        | isEntry = EntryFailed
        | otherwise = LibraryParse path source
      importFailed = ImportFailed (labelOf isEntry path) source
  imports <- either (Left . parseFailed) Right (parseImports source)
  (scope, brought, done') <- importScope files path (labelOf isEntry path) source imports (path : stack) done
  -- The stack ends at the file the build starts from, and a world names
  -- an imported effect by where its file is from there.
  let fromEntry = makeRelative (takeDirectory (last (path : stack))) path
      direct = nub [importPath path (idPath d) | d <- imports]
      -- Everything a library's visit reads: its text, where it is, and
      -- what each file it imports gives the files that import it. A file
      -- it reads through another is in that one's interface.
      key =
        hashText . unlines $
          ["visit", path, fromEntry, T.unpack source]
            <> [p <> " " <> maybe "?" (renderHash . visitInterface) (M.lookup p (doneVisited done')) | p <- direct]
  case M.lookup path (doneVisits done') of
    -- The same file, reading the same things, as the last build visited
    -- it. Nothing in it is parsed, resolved or checked again.
    Just before
      | role == Library,
        visitKey before == key ->
          pure (record path before (CacheStats (visitUnits before) 0) done', visitWritten before, visitWritten before, visitItems before)
    _ -> do
      program <- either (Left . parseFailed) Right (parseSyntax (knownIn scope (doneModules done')) source)
      -- A library binds and runs nothing, and the file a build starts from
      -- binds main, which is what it runs.
      let units = splitUnits program
      case role of
        Printed -> pure ()
        Entry -> unless (pEntry program) (Left (importFailed (NoEntry (exprAnn (pBody program)))))
        Library -> do
          when (pEntry program) (Left (importFailed (LibraryHasMain (mainSpan (pBody program)))))
          case exprBody (unitEntry units) of
            Lit LUnit | emptySpan (exprAnn (unitEntry units)) -> pure ()
            _ -> Left (importFailed (LibraryRuns (exprAnn (unitEntry units))))
      checkScope importFailed program units scope
      -- Every file it imports, whatever it names from each. Two imports may
      -- bring one name from two files, and both files are still linked, so an
      -- instance in either is in scope.
      let used = map (doneModules done' M.!) (nub [importPath path (idPath d) | d <- imports])
      checkCases importFailed program scope (concatMap modTypes used) (doneModules done')
      checkTypeNames importFailed program scope (concatMap modTypes used) (doneModules done')
      let depTypes = dedupe tdName (concatMap modTypes used)
          depEffects = dedupe edName (concatMap modEffects used)
          depClasses = dedupe cdName (concatMap modClasses used)
          depInstances = dedupe inMethods (concatMap modInstances used)
          -- A library's own code moves to its base before it is resolved and
          -- checked, so its spans are the same here as in every file that
          -- imports it. What it imported is there already.
          base = if isEntry then 0 else fileBase path
          renamed = moveProgram base (renameImported scope program)
          items = [(it, exported, map fst pairs) | (it, exported, pairs) <- brought]
          -- An error found after the move is shown against the file at its
          -- base.
          atBase = joinSources mempty [(path, base, source)]
          flat =
            renamed
              { pImports = [],
                pTypes = depTypes <> pTypes renamed,
                pDecls = depEffects <> pDecls renamed,
                pClasses = depClasses <> pClasses renamed,
                pInstances = depInstances <> pInstances renamed,
                -- A library is checked against what it imports, by its
                -- interface, so none of the values below it is in its program.
                -- Then each file is resolved, cut and checked once. The file a
                -- build starts from gets them after it is resolved: see below.
                pBody = pBody renamed
              }
      resolved <- either (Left . (if isEntry then parseFailed else LibraryParse path atBase) . Resolve) Right (resolve flat)
      if isEntry
        then do
          -- Every library value the file reaches, each once, as its own
          -- file's check resolved it, in an order where each comes after what
          -- it names: one program, for everything after the typecheck. None is
          -- resolved again, and none that nothing reaches is put in.
          let libraryValues = dedupeValues (concatMap (\file -> M.findWithDefault [] file (doneValues done')) (reverse (doneOrder done')))
              whole = resolved {pBody = afterBuiltins (reachedValues resolved libraryValues) (pBody resolved)}
          pure (done', whole, program, items)
        else do
          let reexports = M.fromListWith (<>) [(alias, [export]) | (_, True, pairs) <- brought, (alias, export) <- pairs]
              -- Each name the file defines, and what it gives the files that
              -- import it: what it wrote @export@ in front of.
              public = publicNames program
              whole = ownModule path fromEntry resolved depTypes depEffects depClasses depInstances
              made =
                whole
                  { modExports = M.filter (not . null) (M.mapWithKey (\n -> filter (\e -> S.member (spaceOf e, n) public)) (modExports whole)),
                    modPrivate = S.fromList [(spaceOf e, n) | (n, es) <- M.toList (modExports whole), e <- es, not (S.member (spaceOf e, n) public)]
                  }
          -- A library is checked as a file that imports it sees it: renamed,
          -- each binding wrapped round the next. So every unit of it is the
          -- unit an importer checks, and the cache has it for them.
          asImported <-
            either (Left . LibraryParse path atBase . Resolve) Right . resolve $
              resolved
                { pTypes = modTypes made,
                  pDecls = modEffects made,
                  pClasses = modClasses made,
                  pInstances = modInstances made,
                  pBody = foldr wrapValue (Expr (Span 0 0) (Lit LUnit)) (modValues made),
                  pTests = []
                }
          let (checked, cache', stats, own) = typecheckCachedWith (doneImported done') (doneCache done') asImported
              -- Only what the file defines. The instances every program has
              -- are units of every program, so none comes from another file:
              -- one that did would be in scope where its own is placed, and
              -- give that unit another key.
              names = S.fromList (concatMap valueNames (modValues made))
              isOwn = \case
                RefValue n -> S.member n names
                _ -> False
              ownOnly (Imported schemes interfaces checkedValues) =
                Imported
                  (M.restrictKeys schemes names)
                  (M.filterWithKey (\ref _ -> isOwn ref) interfaces)
                  (M.filterWithKey (\ref _ -> isOwn ref) checkedValues)
          (_, _, performed) <- either (Left . LibraryType path atBase) Right checked
          -- A binding may call a function, and the typechecker is what says
          -- whether the function performs.
          case performed of
            [] -> pure ()
            ((Effect e, _) : _) ->
              Left (importFailed (LibraryPerforms (firstCall program) (baseName e)))
          -- The check gives back only the entries it used: the library's own.
          -- The cache it was given has the entries of the file being built,
          -- from the build before, which a check that ends with only its own
          -- would drop. Then a file that imports anything found none of its
          -- own units next time, and watch mode checked all of it on every
          -- edit. So both are kept, and the check of the file itself, which
          -- comes last, gives back what a build used.
          let visit' =
                Visit
                  { visitKey = key,
                    visitInterface =
                      hashText . unlines $
                        [ "interface",
                          show (modExports kept, modReexports kept, modPrivate kept),
                          show (modTypes kept, modEffects kept, modClasses kept, modInstances kept),
                          show (M.toList (importedInterfaces (ownOnly own)))
                        ]
                          <> [maybe "?" (renderHash . visitInterface) (M.lookup p (doneVisited done')) | p <- direct],
                    visitModule = kept,
                    visitOwn = ownOnly own,
                    visitValues = [v | v <- headBindings (pBody asImported), all (`S.member` names) (valueNames v)],
                    visitWritten = program,
                    visitItems = items,
                    visitUsed = cache',
                    visitUnits = cacheHits stats + cacheMisses stats
                  }
              kept = made {modReexports = reexports}
          pure (record path visit' stats done', resolved, program, items)

-- | What a message calls a file. The one a build starts from is @input@,
-- the way it always has been, wherever it is.
labelOf :: Bool -> FilePath -> String
labelOf isEntry path
  | isEntry = "input"
  | otherwise = path

-- | The things a file imports, under the names it imports them as, each with
-- the module it came from.
importScope ::
  Files ->
  FilePath ->
  String ->
  Text ->
  [ImportDecl] ->
  [FilePath] ->
  Done ->
  Either LoadError (M.Map (Space, Text) (Export, FilePath), [(ImportItem, Bool, [(Text, Export)])], Done)
importScope files path label source imports stack done = do
  (scope, brought, done') <- foldM one (mempty, [], done) imports
  pure (scope, reverse brought, done')
  where
    failed = ImportFailed label source
    one (scope, brought, seen) decl = do
      let target = importPath path (idPath decl)
      when (target `elem` stack) $
        Left (failed (ImportCycle (idPathSpan decl) (target : reverse (takeWhile (/= target) stack) <> [target])))
      unless (M.member target files) $
        Left (failed (NoSuchFile (idPathSpan decl) target))
      (seen', imported) <- case M.lookup target (doneModules seen) of
        Just found -> pure (seen, found)
        Nothing -> do
          (after, _) <- visit files target stack seen
          pure (after, doneModules after M.! target)
      scope' <- foldM (item target imported) scope (idItems decl)
      let items = [(it, idExport decl, bringing imported it) | it <- idItems decl]
      pure (scope', reverse items <> brought, seen')
    -- Every name an item brings, under the name it has here.
    bringing imported it =
      let named =
            M.findWithDefault [] (iiName it) (modExports imported)
              <> M.findWithDefault [] (iiName it) (modReexports imported)
          exports = maybe named (\kind -> filter ((== kindSpace kind) . spaceOf) named) (iiKind it)
       in [(importedAs it, export) | export <- exports]
            <> concatMap (operationsOf imported) exports
            <> concatMap (constructorOf imported (importedAs it)) exports
            <> concatMap (methodsOf imported) exports
    item target imported scope it = do
      when (null (bringing imported it)) $
        Left . failed $
          if any (\(space, n) -> n == iiName it && maybe True ((== space) . kindSpace) (iiKind it)) (S.toList (modPrivate imported))
            then NotExported (iiSpan it) (iiName it) target
            else NotDefined (iiSpan it) (iiKind it) (iiName it) target
      foldM
        ( \acc (name, export) -> do
            let key = (spaceOf export, name)
            case M.lookup key acc of
              Just (other, _) | other /= export -> Left (failed (NamedTwice (iiSpan it) name))
              _ -> pure (M.insert key (export, target) acc)
        )
        scope
        (bringing imported it)
    -- A record type brings its constructor, under the name the type is
    -- imported as, because the constructor is the type's own name. So
    -- @import "./coord.hnd" (type Coord as Point)@ builds with @Point { .. }@.
    constructorOf imported alias = \case
      ExType (TyName t) ->
        [ (alias, ExCase (Label t) False)
        | TypeDecl {tdName = TyName t', tdType = TRecord _} <- modTypes imported,
          t' == t
        ]
      _ -> []
    -- A class brings its methods, each under the name its file gave it,
    -- the way an effect brings its operations: a method is no use without
    -- its class, and an instance has to give every one of them.
    methodsOf imported = \case
      ExType name ->
        [ (baseName m, ExValue (Identifier m))
        | decl <- modClasses imported,
          cdName decl == name,
          MethodSig {msName = Identifier m} <- cdMethods decl
        ]
      _ -> []
    -- An effect brings its operations, each under the name its file gave
    -- it, because a handler for the effect has to name every one of them.
    operationsOf imported = \case
      ExEffect effect ->
        [ (baseName op, ExOperation (Operation op))
        | decl <- modEffects imported,
          edName decl == effect,
          OpSig {opName = Operation op} <- edOps decl
        ]
      _ -> []

-- | The cases with no payload a file imports, under the names it uses.
nullaryIn :: M.Map (Space, Text) (Export, FilePath) -> S.Set Label
nullaryIn scope = S.fromList [Label alias | ((CaseSpace, alias), (ExCase _ True, _)) <- M.toList scope]

-- | What the parser knows of the cases a file imports: which carry a unit,
-- and every case of each one's variant, so a match can be checked for an
-- arm for every value. A case of the variant the file does not import is
-- known by its name in the whole program.
knownIn :: M.Map (Space, Text) (Export, FilePath) -> M.Map FilePath Module -> Known
knownIn scope modules =
  Known
    (nullaryIn scope)
    ( M.fromList
        [ (Label alias, (held, map fst cases))
        | ((CaseSpace, alias), (ExCase held _, path)) <- M.toList scope,
          Just m <- [M.lookup path modules],
          TypeDecl {tdType = TVariant cases} <- modTypes m,
          held `elem` map fst cases
        ]
    )
    ( S.fromList
        [ held
        | ((CaseSpace, _), (ExCase _ _, path)) <- M.toList scope,
          Just m <- [M.lookup path modules],
          TypeDecl {tdType = TVariant cases} <- modTypes m,
          (held, TUnit) <- cases
        ]
    )

-- | Nothing the file defines may have a name it also imports, in the same
-- namespace.
checkScope ::
  (ImportError -> LoadError) ->
  Program Span ->
  Units Span ->
  M.Map (Space, Text) (Export, FilePath) ->
  Either LoadError ()
checkScope failed program units scope =
  case [(space, n) | (space, n) <- own, M.member (space, n) scope] of
    [] -> pure ()
    ((space, n) : _) -> Left (failed (NamedTwice (spanOfImport space n) n))
  where
    own =
      [(TypeSpace, n) | TypeDecl {tdName = TyName n} <- pTypes program]
        <> [(CaseSpace, c) | decl <- pTypes program, (Label c, _) <- constructors decl]
        <> [(EffectSpace, e) | EffectDecl {edName = Effect e} <- pDecls program]
        <> [(OperationSpace, o) | decl <- pDecls program, OpSig {opName = Operation o} <- edOps decl]
        <> [(ValueSpace, v) | unit <- unitList units, RefValue (Identifier v) <- unitDefines (unitBody unit)]
    spanOfImport _ n =
      case [iiSpan it | decl <- pImports program, it <- idItems decl, importedAs it == n] of
        (found : _) -> found
        [] -> Span 0 0

-- | A case name that is not in scope makes a variant of its own, open and
-- undeclared. That is what a case nothing declares is for, but a case the
-- file forgot to import becomes one too, and the error is then a page of
-- types that do not match. So a case the file uses, that it neither declares
-- nor imports, is an error when a type it can reach through its imports has
-- a case by that name.
checkCases ::
  (ImportError -> LoadError) ->
  Program Span ->
  M.Map (Space, Text) (Export, FilePath) ->
  [TypeDecl] ->
  M.Map FilePath Module ->
  Either LoadError ()
checkCases failed program scope reachable done =
  case [ (at, c, t, file)
       | (Label c, at) <- sortOn (spanStart . snd) (concatMap casesUsed (pBody program : map testBody (pTests program) <> defaults)),
         not (S.member c known),
         Just (Label renamed, t) <- [M.lookup c reachableCases],
         file <- take 1 [path | (path, m) <- M.toList done, definesCase renamed m]
       ] of
    [] -> pure ()
    ((at, c, t, file) : _) -> Left (failed (CaseNotImported at c t file))
  where
    defaults = [e | decl <- pTypes program, (_, e) <- tdDefaults decl]
    known =
      S.fromList
        ( [c | decl <- pTypes program, (Label c, _) <- constructors decl]
            <> [alias | ((CaseSpace, alias), _) <- M.toList scope]
        )
    reachableCases =
      M.fromList
        [ (baseName c, (Label c, baseName t))
        | decl@TypeDecl {tdName = TyName t} <- reachable,
          (Label c, _) <- constructors decl
        ]
    definesCase renamed m = or [l == Label renamed | ExCase l _ <- concat (M.elems (modExports m))]

-- | A type's name in a signature that is not in scope is an error, and one
-- that a file the program reaches declares is a type the file forgot to
-- import. This says so, and names the file to import it from. A name in
-- lower case is a variable, and never a type, so it is not asked about.
checkTypeNames ::
  (ImportError -> LoadError) ->
  Program Span ->
  M.Map (Space, Text) (Export, FilePath) ->
  [TypeDecl] ->
  M.Map FilePath Module ->
  Either LoadError ()
checkTypeNames failed program scope reachable done =
  case [ (at, n, file)
       | (TyName n, at) <- sortOn (spanStart . snd) (concatMap signatureNames (pBody program : map testBody (pTests program))),
         not (S.member n known),
         Just renamed <- [M.lookup n reachableTypes],
         file <- take 1 [path | (path, m) <- M.toList done, definesType renamed m]
       ] of
    [] -> pure ()
    ((at, n, file) : _) -> Left (failed (TypeNotImported at n file))
  where
    known =
      S.fromList
        ( [n | TypeDecl {tdName = TyName n} <- pTypes program]
            <> [alias | ((TypeSpace, alias), _) <- M.toList scope]
        )
    reachableTypes = M.fromList [(baseName t, TyName t) | TypeDecl {tdName = TyName t} <- reachable]
    definesType renamed m = or [t == renamed | ExType t <- concat (M.elems (modExports m))]

-- | Every type's name a signature in a tree names, where it is written.
signatureNames :: Expr Span -> [(TyName, Span)]
signatureNames (Expr at body) = here <> foldMap signatureNames body
  where
    here = case body of
      Let _ (Just said) _ _ -> [(n, at) | n <- tyNames' said]
      Lambda params _ -> [(n, at) | (_, Just said) <- params, n <- tyNames' said]
      LetRec group _ -> [(n, at) | Just said <- map rbSignature group, n <- tyNames' said]
      _ -> []
    tyNames' = \case
      TNamed n args -> n : concatMap tyNames' args
      TFun from to -> concatMap tyNames' from <> tyNames' to
      TArray inner -> tyNames' inner
      TApply _ args -> concatMap tyNames' args
      TRecord fields -> concatMap (tyNames' . snd) fields
      TVariant cases -> concatMap (tyNames' . snd) cases
      TConstrained inner constraints -> map fst constraints <> tyNames' inner
      _ -> []

-- | Where the first of a file's bindings that calls a function is, outside
-- a lambda. One of them is what performs, when a library does.
firstCall :: Program Span -> Span
firstCall program = case [exprAnn bound | bound <- heads (pBody program), calls bound] of
  (at : _) -> at
  [] -> exprAnn (pBody program)
  where
    heads (Expr _ body) = case body of
      Let _ _ bound rest -> bound : heads rest
      LetRec _ rest -> heads rest
      _ -> []
    calls (Expr _ body) = case body of
      Lambda {} -> False
      App _ _ -> True
      other -> any calls other

-- | Every case a tree names, where it names it.
casesUsed :: Expr Span -> [(Label, Span)]
casesUsed (Expr at body) = here <> foldMap casesUsed body
  where
    here = case body of
      Variant c _ -> [(c, at)]
      Match _ arms -> [(armCase arm, at) | arm <- arms]
      _ -> []

emptySpan :: Span -> Bool
emptySpan at = spanStart at == spanEnd at

dedupe :: (Ord k) => (a -> k) -> [a] -> [a]
dedupe key = go S.empty
  where
    go _ [] = []
    go seen (x : xs)
      | key x `S.member` seen = go seen xs
      | otherwise = x : go (S.insert (key x) seen) xs

dedupeValues :: [Value] -> [Value]
dedupeValues = dedupe valueNames

-------------------------------------------------------------------------------
-- naming what a library defines
-------------------------------------------------------------------------------

-- | What a library gives the files that import it, once it is checked.
--
-- Its own things are everything without a @#@: what it imported was renamed
-- already. A type, an effect and a class get their name and the start of
-- their unit's hash, so two written alike are one. A case and an operation
-- take the hash of the declaration that has them.
--
-- A value is named by where it is: its file, its name, and which binding of
-- that name it is. Its unit's hash is of everything below it, so a name made
-- from that changed with every edit to a body below, and so did the key of
-- every unit that named it, in every file up to the entry. What a caller
-- needs of a value is in its interface, which the caller's key holds.
ownModule :: FilePath -> FilePath -> Program Span -> [TypeDecl] -> [EffectDecl] -> [ClassDecl] -> [InstanceDecl] -> Module
ownModule place file resolved depTypes depEffects depClasses depInstances =
  Module
    { modExports = M.fromListWith (<>) [(n, [export]) | (n, export) <- exports],
      modReexports = mempty,
      modPrivate = mempty,
      modTypes = depTypes <> ownTypes,
      modEffects = depEffects <> ownEffects,
      modClasses = depClasses <> ownClasses,
      modInstances = depInstances <> ownInstances,
      modValues = ownValues
    }
  where
    units = splitUnits resolved
    (hashes, _) = unitHashes units
    hashOf = M.fromList (zip (map UnitId [0 ..]) hashes)
    suffix unitId = "#" <> maybe "" (T.pack . take 16 . renderHash) (M.lookup unitId hashOf)
    numbered = zip (map UnitId [0 ..]) (unitList units)
    isOwn n = not (T.elem '#' n)
    -- Option is every program's, so no file exports it, and so is Eq.
    isOwnType n = isOwn n && TyName n `notElem` map tdName builtinTypes
    isOwnClass n = isOwn n && TyName n `notElem` map cdName builtinClasses
    -- Every name asked about is one this file declares, so a unit has it.
    unitOf ref = case [unitId | (unitId, unit) <- numbered, ref `elem` unitDefines (unitBody unit)] of
      (unitId : _) -> unitId
      [] -> UnitId (-1)

    typeNames =
      M.fromList
        [ (TyName n, TyName (n <> suffix (unitOf (RefType (TyName n)))))
        | TypeDecl {tdName = TyName n} <- pTypes resolved,
          isOwnType n
        ]
    caseNames =
      M.fromList
        [ (Label c, Label (c <> suffix (unitOf (RefType (TyName t)))))
        | decl@TypeDecl {tdName = TyName t} <- pTypes resolved,
          isOwnType t,
          (Label c, _) <- constructors decl
        ]
    effectNames =
      M.fromList
        [ (Effect e, Effect (e <> suffix (unitOf (RefEffect (Effect e)))))
        | EffectDecl {edName = Effect e} <- pDecls resolved,
          isOwn e
        ]
    operationNames =
      M.fromList
        [ (Operation o, Operation (o <> suffix (unitOf (RefEffect (Effect e)))))
        | EffectDecl {edName = Effect e, edOps = ops} <- pDecls resolved,
          isOwn e,
          OpSig {opName = Operation o} <- ops
        ]
    -- A class is named by its unit's hash, and so are its methods, the way
    -- an effect's operations are.
    classNames =
      M.fromList
        [ (TyName n, TyName (n <> suffix (unitOf (RefType (TyName n)))))
        | ClassDecl {cdName = TyName n} <- pClasses resolved,
          isOwnClass n
        ]
    methodNames =
      M.fromList
        [ (Identifier m, Identifier (m <> suffix (unitOf (RefType (TyName c)))))
        | ClassDecl {cdName = TyName c, cdMethods = methods} <- pClasses resolved,
          isOwnClass c,
          MethodSig {msName = Identifier m} <- methods
        ]
    globals = Renames (typeNames <> classNames) caseNames effectNames operationNames

    ownClasses =
      [ (renameClassDecl globals methodNames c) {cdFile = Just file}
      | c <- pClasses resolved,
        isOwnClass (unTyName (cdName c))
      ]
    -- An instance's methods are bindings, renamed as its own bindings are.
    -- An instance of a class it imported names that class's methods, which
    -- were renamed when they were imported.
    ownInstances =
      [ i
          { inClass = look (rTypes globals) (inClass i),
            inType = renameTy globals mempty (inType i),
            inContext = [(look (rTypes globals) c, v) | (c, v) <- inContext i],
            inMethods = [(look methodNames m, look bindingNames held) | (m, held) <- inMethods i],
            inDictionary = look bindingNames (inDictionary i)
          }
      | i <- pInstances resolved,
        all (\(_, Identifier held) -> isOwn held) (inMethods i),
        inDictionary i `notElem` builtinDictionaries
      ]
    bindingNames =
      M.fromList
        [ (old, new)
        | (old', new') <- zip ownBlock ownValues,
          (old, new) <- zip (valueNames old') (valueNames new')
        ]

    ownTypes =
      [ (renameTypeDecl globals d) {tdFile = Just file}
      | d <- pTypes resolved,
        isOwnType (unTyName (tdName d))
      ]
    ownEffects =
      [ (renameEffectDecl globals d) {edFile = Just file}
      | d <- pDecls resolved,
        d /= testEffect,
        isOwn (unEffect (edName d))
      ]

    -- A library's program has only its own bindings, after the instances
    -- every program has, which come first and are nobody's own.
    ownBlock = drop builtinCount (headBindings (pBody resolved))
    ownValues = renameValues globals methodNames (zip ownBlock (zipWith placed firstNames (occurrences firstNames)))
    -- A group is named by its first binding's name.
    firstNames = [n | value <- ownBlock, let n = case valueNames value of (Identifier first : _) -> first; [] -> T.empty]
    -- How many bindings of the same name come before each.
    occurrences = snd . mapAccumL (\seen n -> (M.insertWith (+) n (1 :: Int) seen, M.findWithDefault 0 n seen)) M.empty
    placed n k = "#" <> T.pack (take 16 (renderHash (hashText (unlines ["value", place, T.unpack n, show k]))))
    builtinCount = length [() | i <- pInstances resolved, inDictionary i `elem` builtinDictionaries] * 2
    builtinDictionaries = map (inDictionary . fst) builtinInstances

    -- A name bound twice is exported as the last binding of it, the one the
    -- end of the file sees.
    valueExports =
      M.toList . M.fromList $
        concat
          [ zipWith (\(Identifier old) new -> (old, ExValue new)) (valueNames old') (valueNames new')
          | (old', new') <- zip ownBlock ownValues
          ]

    exports =
      [(n, ExType new) | (TyName n, new) <- M.toList typeNames]
        <> [ (c, ExCase new (payload == TUnit))
           | decl@TypeDecl {tdName = TyName t} <- pTypes resolved,
             isOwnType t,
             (Label c, payload) <- constructors decl,
             Just new <- [M.lookup (Label c) caseNames]
           ]
        <> [(e, ExEffect new) | (Effect e, new) <- M.toList effectNames]
        <> [(o, ExOperation new) | (Operation o, new) <- M.toList operationNames]
        <> [(n, ExType new) | (TyName n, new) <- M.toList classNames]
        <> valueExports

    unTyName (TyName n) = n
    unEffect (Effect e) = e

-- | The bindings at the head of a block, until the first thing that is not
-- one.
headBindings :: Expr Span -> [Value]
headBindings (Expr _ body) = case body of
  Let name said bound rest -> ValueLet name said bound : headBindings rest
  LetRec group rest -> ValueGroup group : headBindings rest
  _ -> []

-- | Rename a library's own bindings, and every use of them after them.
--
-- A use is renamed only where the name is free, so a binder inside a body
-- that has the same name keeps what it binds.
renameValues :: Renames -> M.Map Identifier Identifier -> [(Value, Text)] -> [Value]
renameValues globals methods = go methods
  where
    go _ [] = []
    go env ((value, suffix) : more) = case value of
      ValueLet (Identifier n) said bound ->
        let new = Identifier (n <> suffix)
            env' = M.insert (Identifier n) new env
         in ValueLet new (renameTy globals mempty <$> said) (renameFree env (renameExpr globals bound))
              : go env' more
      ValueGroup group ->
        let env' = foldr (\b -> M.insert (rbName b) (suffixed (rbName b))) env group
            suffixed (Identifier n) = Identifier (n <> suffix)
         in ValueGroup
              [ b
                  { rbName = suffixed (rbName b),
                    rbSignature = renameTy globals mempty <$> rbSignature b,
                    rbBody = renameFree (foldr M.delete env' (rbParams b)) (renameExpr globals (rbBody b))
                  }
              | b <- group
              ]
              : go env' more

-------------------------------------------------------------------------------
-- renaming what a file imports
-------------------------------------------------------------------------------

-- | Every use of an imported name becomes the name the whole program knows
-- it by.
renameImported :: M.Map (Space, Text) (Export, FilePath) -> Program Span -> Program Span
renameImported scope program =
  program
    { pTypes = map (renameTypeDecl globals) (pTypes program),
      pDecls = map (renameEffectDecl globals) (pDecls program),
      pClasses = map (renameClassDecl globals mempty) (pClasses program),
      -- An instance of an imported class names its methods, and the type
      -- it is for may be imported too.
      pInstances =
        [ i
            { inClass = look (rTypes globals) (inClass i),
              inType = renameTy globals mempty (inType i),
              inContext = [(look (rTypes globals) c, v) | (c, v) <- inContext i],
              inMethods = [(look values m, held) | (m, held) <- inMethods i]
            }
        | i <- pInstances program
        ],
      pBody = renameFree values (renameExpr globals (pBody program)),
      pTests = [t {testBody = renameFree values (renameExpr globals (testBody t))} | t <- pTests program]
    }
  where
    pick :: (Ord k) => Space -> (Text -> k) -> M.Map k Export
    pick space build = M.fromList [(build alias, export) | ((s, alias), (export, _)) <- M.toList scope, s == space]
    globals =
      Renames
        (M.mapMaybe (\case ExType t -> Just t; _ -> Nothing) (pick TypeSpace TyName))
        (M.mapMaybe (\case ExCase c _ -> Just c; _ -> Nothing) (pick CaseSpace Label))
        (M.mapMaybe (\case ExEffect e -> Just e; _ -> Nothing) (pick EffectSpace Effect))
        (M.mapMaybe (\case ExOperation o -> Just o; _ -> Nothing) (pick OperationSpace Operation))
    values = M.mapMaybe (\case ExValue v -> Just v; _ -> Nothing) (pick ValueSpace Identifier)

-------------------------------------------------------------------------------
-- renames
-------------------------------------------------------------------------------

-- | New names for the four namespaces that are not scoped. A name means the
-- same thing everywhere in a file, so these rename every use.
data Renames = Renames
  { rTypes :: M.Map TyName TyName,
    rCases :: M.Map Label Label,
    rEffects :: M.Map Effect Effect,
    rOperations :: M.Map Operation Operation
  }

look :: (Ord k) => M.Map k k -> k -> k
look table k = M.findWithDefault k k table

-- | A written type. A parameter in scope hides a declared type of its name.
renameTy :: Renames -> S.Set TyVar -> Ty -> Ty
renameTy r params = go
  where
    go = \case
      TVar v@(TyVar n)
        | not (S.member v params),
          Just new <- M.lookup (TyName n) (rTypes r) ->
            TNamed new []
      TNamed n args -> TNamed (look (rTypes r) n) (map go args)
      TRecord fields -> TRecord [(f, go t) | (f, t) <- fields]
      TVariant cases -> TVariant [(look (rCases r) c, go t) | (c, t) <- cases]
      TFun from to -> TFun (map go from) (go to)
      TArray inner -> TArray (go inner)
      TApply v args -> TApply v (map go args)
      -- A constraint names a class, which an import renames as a type.
      TConstrained inner constraints -> TConstrained (go inner) [(look (rTypes r) c, v) | (c, v) <- constraints]
      other -> other

renameTypeDecl :: Renames -> TypeDecl -> TypeDecl
renameTypeDecl r decl =
  decl
    { tdName = look (rTypes r) (tdName decl),
      tdType = renameTy r (S.fromList (tdParams decl)) (tdType decl),
      -- A default is renamed with the file that declares it, so a file
      -- that builds the record without importing a case the default names
      -- still gets that case.
      tdDefaults = [(f, renameExpr r e) | (f, e) <- tdDefaults decl]
    }

-- | A class, its methods and the types they mention.
renameClassDecl :: Renames -> M.Map Identifier Identifier -> ClassDecl -> ClassDecl
renameClassDecl r methods decl =
  decl
    { cdName = look (rTypes r) (cdName decl),
      cdSupers = map (look (rTypes r)) (cdSupers decl),
      cdMethods =
        [ m {msName = look methods (msName m), msType = renameTy r (S.singleton (cdParam decl)) (msType m)}
        | m <- cdMethods decl
        ]
    }

renameEffectDecl :: Renames -> EffectDecl -> EffectDecl
renameEffectDecl r decl =
  decl
    { edName = look (rEffects r) (edName decl),
      edOps =
        [ op
            { opName = look (rOperations r) (opName op),
              opParam = renameTy r params (opParam op),
              opResult = renameTy r params (opResult op)
            }
        | op <- edOps decl
        ]
    }
  where
    params = S.fromList (edParams decl)

-- | Cases, effects, operations and written types, everywhere in a tree.
renameExpr :: Renames -> Expr a -> Expr a
renameExpr r (Expr at body) = Expr at $ case fmap (renameExpr r) body of
  Variant c payload -> Variant (look (rCases r) c) payload
  Match subject arms -> Match subject [arm {armCase = look (rCases r) (armCase arm)} | arm <- arms]
  Perform e o arg -> Perform (look (rEffects r) e) (look (rOperations r) o) arg
  Handle handled handler ->
    Handle
      handled
      handler
        { hEffect = look (rEffects r) (hEffect handler),
          hClauses = [c {cOperation = look (rOperations r) (cOperation c)} | c <- hClauses handler]
        }
  Let n said bound rest -> Let n (renameTy r mempty <$> said) bound rest
  LetRec group rest ->
    LetRec [b {rbSignature = renameTy r mempty <$> rbSignature b} | b <- group] rest
  other -> other

-- | Rename the names that are free, and leave alone any a binder inside has
-- taken back.
renameFree :: M.Map Identifier Identifier -> Expr a -> Expr a
renameFree env e@(Expr at body)
  | M.null env = e
  | otherwise = Expr at $ case body of
      Var n -> Var (look env n)
      Lambda params inner -> Lambda params (renameFree (foldr (M.delete . fst) env params) inner)
      Let n said bound rest -> Let n said (renameFree env bound) (renameFree (M.delete n env) rest)
      LetRec group rest ->
        let inner = foldr (M.delete . rbName) env group
         in LetRec
              [b {rbBody = renameFree (foldr M.delete inner (rbParams b)) (rbBody b)} | b <- group]
              (renameFree inner rest)
      Match subject arms ->
        Match
          (renameFree env subject)
          [arm {armBody = renameFree (M.delete (armBind arm) env) (armBody arm)} | arm <- arms]
      Handle handled handler ->
        let held = maybe env (\(n, _) -> M.delete n env) (hState handler)
         in Handle
              (renameFree env handled)
              handler
                { hState = (\(n, first) -> (n, renameFree env first)) <$> hState handler,
                  hReturn = (\(n, returned) -> (n, renameFree (M.delete n held) returned)) <$> hReturn handler,
                  hClauses =
                    [ c {cBody = renameFree (M.delete (cParam c) (M.delete (cContinuation c) held)) (cBody c)}
                    | c <- hClauses handler
                    ]
                }
      other -> fmap (renameFree env) other

-------------------------------------------------------------------------------
-- what a file names
-------------------------------------------------------------------------------

-- | What a file gives the files that import it, in each namespace, by the
-- names it wrote: each declaration and top-level binding it wrote @export@
-- in front of. A type brings its cases, or its constructor, an effect its
-- operations, and a class its methods.
publicNames :: Program Span -> S.Set (Space, Text)
publicNames program =
  S.fromList $
    concat
      [ (TypeSpace, n) : [(CaseSpace, c) | (Label c, _) <- constructors d]
      | d@TypeDecl {tdName = TyName n} <- pTypes program,
        marked (tdSpan d)
      ]
      <> concat
        [ (EffectSpace, e) : [(OperationSpace, o) | OpSig {opName = Operation o} <- edOps d]
        | d@EffectDecl {edName = Effect e} <- pDecls program,
          marked (edSpan d)
        ]
      <> concat
        [ (TypeSpace, n) : [(ValueSpace, m) | MethodSig {msName = Identifier m} <- cdMethods d]
        | d@ClassDecl {cdName = TyName n} <- pClasses program,
          marked (cdSpan d)
        ]
      <> [(ValueSpace, n) | (at, Identifier n) <- tops (pBody program), S.member at starts]
  where
    starts = S.fromList (pExports program)
    marked at = S.member (spanStart at) starts
    tops (Expr at body) = case body of
      Let n _ _ rest -> (spanStart at, n) : tops rest
      LetRec group rest -> [(spanStart at, rbName b) | b <- group] <> tops rest
      _ -> []

-------------------------------------------------------------------------------
-- what the entry point reaches
-------------------------------------------------------------------------------

-- | The library values a program reaches, in the order given. A program's
-- own bindings all stay, used or not, the way they always have, so what
-- they name is reached, and so is what its tests name.
--
-- Every value names every instance binding placed before it, because a
-- method call may need any of them. Each library's are placed before the
-- program's own bindings, so every one is reached.
reachedValues :: Program Span -> [Value] -> [Value]
reachedValues program values = filter (any (`S.member` reached) . valueNames) values
  where
    instanceNames =
      S.fromList
        [ held
        | i <- pInstances program,
          held <- inDictionary i : map snd (inMethods i)
        ]
    roots =
      freeVars (pBody program)
        <> foldMap (freeVars . testBody) (pTests program)
        <> instanceNames
    -- What each name's binding names. A group's names all name what the
    -- whole group does.
    names =
      M.fromList
        [ (name, free)
        | value <- values,
          let free = valueFree value,
          name <- valueNames value
        ]
    valueFree = \case
      ValueLet _ _ bound -> freeVars bound
      ValueGroup group ->
        foldMap (\b -> foldr S.delete (freeVars (rbBody b)) (rbParams b)) group
          `S.difference` S.fromList (map rbName group)
    reached = go S.empty (S.toList roots)
    go seen [] = seen
    go seen (n : more)
      | S.member n seen = go seen more
      | otherwise = case M.lookup n names of
          Nothing -> go seen more
          Just free -> go (S.insert n seen) (S.toList free <> more)

-- | The library values, put after the instance bindings every program has,
-- which come first, and before everything else.
afterBuiltins :: [Value] -> Expr Span -> Expr Span
afterBuiltins values expr@(Expr at body) = case body of
  Let n said bound rest | S.member n builtinNames -> Expr at (Let n said bound (afterBuiltins values rest))
  LetRec group rest | all ((`S.member` builtinNames) . rbName) group -> Expr at (LetRec group (afterBuiltins values rest))
  _ -> foldr wrapValue expr values
  where
    builtinNames = S.fromList [held | (i, _) <- builtinInstances, held <- inDictionary i : map snd (inMethods i)]

-------------------------------------------------------------------------------
-- messages
-------------------------------------------------------------------------------

-- | Render an error. The file a build starts from is called @input@, the way
-- it always has been. Any other is called by its path.
renderLoadError :: Text -> LoadError -> String
renderLoadError entrySource = \case
  EntryFailed err -> renderParseError entrySource err
  ImportFailed path source err -> relabel path (reportAt Plain source (importSpan err) (importMessage err))
  LibraryParse path source err -> relabel path (renderParseError source err)
  LibraryType path source err -> relabel path (renderTypeError source err)

-- | Where a file's block binds main: from its @let@ to the end of what it
-- binds. A binding's own span covers the rest of the block too.
mainSpan :: Expr Span -> Span
mainSpan (Expr at body) = case body of
  Let (Identifier "main") _ bound _ -> Span (spanStart at) (spanEnd (exprAnn bound))
  LetRec group _ | any ((== Identifier "main") . rbName) group -> Span (spanStart at) (maximum (map (spanEnd . exprAnn . rbBody) group))
  Let _ _ _ rest -> mainSpan rest
  LetRec _ rest -> mainSpan rest
  _ -> at

importSpan :: ImportError -> Span
importSpan = \case
  NoSuchFile s _ -> s
  ImportCycle s _ -> s
  NotDefined s _ _ _ -> s
  NotExported s _ _ -> s
  NamedTwice s _ -> s
  LibraryRuns s -> s
  LibraryHasMain s -> s
  LibraryPerforms s _ -> s
  NoEntry s -> s
  CaseNotImported s _ _ _ -> s
  TypeNotImported s _ _ -> s

importMessage :: ImportError -> String
importMessage = \case
  NoSuchFile _ path -> "there is no file " <> path <> " to import"
  ImportCycle _ paths -> "these files import each other: " <> unwords (zipWith (<>) paths (replicate (length paths - 1) " ->" <> [""]))
  NotDefined _ Nothing n path -> path <> " has nothing called " <> T.unpack n
  NotExported _ n path -> path <> " does not export " <> T.unpack n <> ". Write export in front of it there to give it to the files that import it"
  NotDefined _ (Just kind) n path ->
    path <> " has no " <> kindNoun kind <> " called " <> T.unpack n
  NamedTwice _ n -> "two things here are called " <> T.unpack n
  LibraryRuns _ -> "a file that is imported runs nothing, so no binding of it performs when it is bound"
  LibraryHasMain _ -> "a file that is imported binds no main: only the file a build starts from runs"
  LibraryPerforms _ e -> "a file that is imported performs nothing, and a binding here calls something that performs " <> T.unpack e
  NoEntry _ -> "the program binds no main to run: what a program runs is let main = .."
  -- A record type's constructor is the type's own name.
  CaseNotImported _ c t path
    | c == t -> T.unpack c <> " is not imported. It builds the record type " <> T.unpack t <> ", from " <> path <> ", so import the type from there"
    | otherwise -> T.unpack c <> " is not imported. It is a case of " <> T.unpack t <> ", from " <> path <> ", so import it from there"
  TypeNotImported _ n path -> "the type " <> T.unpack n <> " is not imported. It is from " <> path <> ", so import it from there"

-- | A report names its file @input@, as @input\@3:4@, or as @input:3:4@ at
-- the start of a line. Another file, or the entry file on the command line,
-- is named by its path.
relabel :: FilePath -> String -> String
relabel path = unlines . map one . lines
  where
    one line = case breakOn "input@" line of
      Just (before, after) -> before <> path <> "@" <> after
      -- A position by itself starts its line.
      Nothing -> case stripPrefix "input:" line of
        Just after@(c : _) | isDigit c -> path <> ":" <> after
        _ -> line
    breakOn needle = go ""
      where
        go _ [] = Nothing
        go seen rest@(c : cs)
          | needle `isPrefixOf` rest = Just (reverse seen, drop (length needle) rest)
          | otherwise = go (c : seen) cs
