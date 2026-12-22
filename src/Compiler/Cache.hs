-- | What a build made, kept on disk by the hash of everything that made it.
--
-- A key names the compiler, what was asked for, every unit of the program,
-- and the file of each effect and type that came from another file, so a
-- result found under it is the result a build would make again. Spans are
-- not in a unit's hash, so an edit to a comment or to whitespace finds what
-- the last build made. Where an effect's file is, from the entry, names its
-- WIT interface (Compiler.Wasm.Wit.interfaceName), so the same program
-- built from another folder is another build.
--
-- Nothing in the cache is ever wrong, only unused. See "Where results go" in
-- the roadmap.
module Compiler.Cache
  ( Cache,
    openCache,
    noCache,
    compilerIdentity,
    buildKey,
    cached,
    lookupCache,
    storeCache,
  )
where

import Compiler.Types (EffectDecl (..), Program (..), TypeDecl (..))
import Compiler.Unit (UnitHash, hashText, renderHash, splitUnits, testHash, unitHashes)
import Control.Exception (IOException, try)
import Control.Monad (forM_, when)
import Data.ByteString.Lazy qualified as L
import Data.Either (rights)
import Data.List (isPrefixOf, sortOn)
import Data.Ord (Down (..))
import Data.Time.Clock (getCurrentTime)
import System.Directory
  ( XdgDirectory (XdgCache),
    createDirectoryIfMissing,
    getFileSize,
    getModificationTime,
    getXdgDirectory,
    listDirectory,
    removeFile,
    renameFile,
    setModificationTime,
  )
import System.Environment (getExecutablePath, lookupEnv)
import System.FilePath ((</>))
import System.IO (hClose, openBinaryTempFile)

-- | Where results are kept, or 'Nothing' when the cache is off.
newtype Cache = Cache (Maybe FilePath)

-- | A cache that keeps nothing and finds nothing, the way
-- @HANDLER_CACHE=off@ does, for a caller that wants a run from nothing
-- without setting the environment.
noCache :: Cache
noCache = Cache Nothing

-- | The cache directory. @HANDLER_CACHE@ names another, and
-- @HANDLER_CACHE=off@ turns the cache off.
openCache :: IO Cache
openCache = do
  said <- lookupEnv "HANDLER_CACHE"
  case said of
    Just "off" -> pure (Cache Nothing)
    Just dir -> pure (Cache (Just dir))
    Nothing -> Cache . Just <$> getXdgDirectory XdgCache "handler"

-- | What tells this compiler from another: where it is, how big it is and
-- when it was built. Hashing the whole executable would say the same thing,
-- and read tens of megabytes to say it.
compilerIdentity :: IO String
compilerIdentity = do
  path <- getExecutablePath
  size <- getFileSize path
  built <- getModificationTime path
  pure (unwords [path, show size, show built])

-- | The key of one thing a build makes from a program.
buildKey :: String -> String -> Program a -> UnitHash
buildKey compiler output program =
  hashText . unlines $
    ["build", compiler, output]
      <> map renderHash hashes
      <> [renderHash entry]
      -- A build checks the tests, so a changed test is a changed build.
      <> map (renderHash . testHash) (pTests program)
      -- The WIT names an imported effect, and a type it clashes with, after
      -- its file.
      <> ["effect file " <> file | Just file <- map edFile (pDecls program)]
      <> ["type file " <> file | Just file <- map tdFile (pTypes program)]
  where
    (hashes, entry) = unitHashes (splitUnits program)

-- | The result under this key, or what the action makes, kept under it.
cached :: Cache -> UnitHash -> IO L.ByteString -> IO L.ByteString
cached cache key make =
  lookupCache cache key >>= \case
    Just found -> pure found
    Nothing -> do
      made <- make
      storeCache cache key made
      pure made

-- | What is kept under a key. Finding it marks it used.
lookupCache :: Cache -> UnitHash -> IO (Maybe L.ByteString)
lookupCache (Cache Nothing) _ = pure Nothing
lookupCache (Cache (Just dir)) key = do
  let path = dir </> renderHash key
  found <- try (L.readFile path) :: IO (Either IOException L.ByteString)
  case found of
    Right bytes -> do
      _ <- L.length bytes `seq` try' (getCurrentTime >>= setModificationTime path)
      pure (Just bytes)
    Left _ -> pure Nothing

-- | Keep something under a key.
--
-- It is written under another name and then renamed, so a half-written
-- file is never read, and two builds at once cannot spoil each other. A
-- cache that cannot be written to is no cache, and not an error.
storeCache :: Cache -> UnitHash -> L.ByteString -> IO ()
storeCache (Cache Nothing) _ _ = pure ()
storeCache (Cache (Just dir)) key made = do
  _ <- try' $ do
    createDirectoryIfMissing True dir
    (temporary, handle) <- openBinaryTempFile dir "writing"
    L.hPut handle made
    hClose handle
    renameFile temporary (dir </> renderHash key)
    keepNewest dir
  pure ()

try' :: IO a -> IO (Either IOException a)
try' = try

-- | Keep the results used most recently, and drop the rest.
keepNewest :: FilePath -> IO ()
keepNewest dir = do
  names <- filter (not . isPrefixOf "writing") <$> listDirectory dir
  when (length names > limit) $ do
    dated <- rights <$> traverse (\name -> try' ((,) name <$> getModificationTime (dir </> name))) names
    forM_ (drop limit (sortOn (Down . snd) dated)) $ \(name, _) ->
      try (removeFile (dir </> name)) :: IO (Either IOException ())
  where
    -- A test's result is a file of its own, and a small one.
    limit = 5000
