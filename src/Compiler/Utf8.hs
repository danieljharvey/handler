-- | The compiler's text is UTF-8, whatever the locale says.
--
-- GHC reads and writes text in the locale's encoding. A Linux runner or
-- container often sets no locale, and then that encoding is ASCII: the
-- compiler cannot read a source file with an accent in a comment, and it
-- stops when it draws an error's frame. Each executable calls 'useUtf8'
-- first, so the locale changes nothing.
module Compiler.Utf8 (useUtf8) where

import GHC.IO.Encoding (setFileSystemEncoding, setForeignEncoding, setLocaleEncoding, utf8)
import System.IO (hSetEncoding, mkTextEncoding, stderr, stdin, stdout)

-- | Read and write UTF-8: files opened from now on, and the standard
-- handles. A file name that is not UTF-8 still round-trips.
useUtf8 :: IO ()
useUtf8 = do
  setLocaleEncoding utf8
  setForeignEncoding utf8
  setFileSystemEncoding =<< mkTextEncoding "UTF-8//ROUNDTRIP"
  mapM_ (`hSetEncoding` utf8) [stdin, stdout, stderr]
