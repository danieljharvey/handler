-- | What a build made, kept on disk by the hash of everything that made it.
--
-- A key names the compiler, what was asked for, and every unit of the
-- program, so a result found under it is the result a build would make
-- again. Spans are not in a unit's hash, and nothing a build writes depends
-- on where anything is, so an edit to a comment or to whitespace finds what
-- the last build made.
--
-- Nothing in the cache is ever wrong, only unused. See "Where results go" in
-- the roadmap.
module Compiler.Cache
  ( Cache,
    openCache,
    compilerIdentity,
    buildKey,
    cached,
  )
where

import Compiler.Types (Program (..))
import Compiler.Unit (UnitHash, hashText, renderHash, splitUnits, testHash, unitHashes)
import Control.Exception (IOException, try)
import Control.Monad (forM_, when)
import Data.ByteString.Lazy qualified as L
import Data.List (sortOn)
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
  where
    (hashes, entry) = unitHashes (splitUnits program)

-- | The result under this key, or what the action makes, kept under it.
--
-- A file is written under another name and then renamed, so a half-written
-- one is never read, and two builds at once cannot spoil each other. Reading
-- a file marks it used.
cached :: Cache -> UnitHash -> IO L.ByteString -> IO L.ByteString
cached (Cache Nothing) _ make = make
cached (Cache (Just dir)) key make = do
  let path = dir </> renderHash key
  found <- try (L.readFile path) :: IO (Either IOException L.ByteString)
  case found of
    Right bytes -> do
      _ <- L.length bytes `seq` try' (getCurrentTime >>= setModificationTime path)
      pure bytes
    Left _ -> do
      made <- make
      _ <- try' $ do
        createDirectoryIfMissing True dir
        (temporary, handle) <- openBinaryTempFile dir "writing"
        L.hPut handle made
        hClose handle
        renameFile temporary path
        keepNewest dir
      pure made
  where
    try' :: IO a -> IO (Either IOException a)
    try' = try

-- | Keep the results used most recently, and drop the rest.
keepNewest :: FilePath -> IO ()
keepNewest dir = do
  names <- listDirectory dir
  when (length names > limit) $ do
    dated <- traverse (\name -> (,) name <$> getModificationTime (dir </> name)) names
    forM_ (drop limit (sortOn (Down . snd) dated)) $ \(name, _) ->
      try (removeFile (dir </> name)) :: IO (Either IOException ())
  where
    limit = 500
