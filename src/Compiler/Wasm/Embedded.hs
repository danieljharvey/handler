-- | A core module run inside the compiler, by the wasmtime it links.
--
-- The module is a file's tests, built by "Compiler.Test". It imports two
-- operations, @start@ and @report@, which @cbits/wasm_tests.c@ serves: a
-- test begins, and a check said this. Each @start@ gives the store a fresh
-- budget of fuel, so each test has its own.
module Compiler.Wasm.Embedded
  ( Event (..),
    Ending (..),
    runEmbedded,
  )
where

import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as BC
import Data.ByteString.Unsafe qualified as BU
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import Data.Text.Encoding.Error qualified as TE
import Data.Word (Word64)
import Foreign.C.String (CString)
import Foreign.C.Types (CInt (..), CSize (..))
import Foreign.Marshal.Alloc (alloca)
import Foreign.Ptr (Ptr, castPtr, nullPtr)
import Foreign.Storable (peek)

-- Safe, since a run can take seconds, and the runtime goes on meanwhile.
foreign import ccall safe "handler_run_tests"
  c_run_tests :: CString -> CSize -> Word64 -> Ptr CString -> Ptr CSize -> IO CInt

foreign import ccall unsafe "handler_free_log"
  c_free_log :: CString -> IO ()

-- | What the module did, in order.
data Event
  = -- | Work item n began.
    Started Int
  | -- | A check said this, with its title.
    Reported Bool Text
  deriving (Eq, Show)

-- | How the run ended.
data Ending
  = Completed
  | -- | A work item used up its fuel. It is the last one that started.
    OutOfFuel
  | -- | The module trapped, in the last work item that started.
    Trapped
  | -- | The module did not assemble, compile, link or start, and why.
    Failed String
  deriving (Eq, Show)

-- | Run a module, written as text, with this much fuel for each work item.
runEmbedded :: BS.ByteString -> Word64 -> IO ([Event], Ending)
runEmbedded wat fuel =
  BU.unsafeUseAsCStringLen wat $ \(text, len) ->
    alloca $ \logOut ->
      alloca $ \lenOut -> do
        answer <- c_run_tests text (fromIntegral len) fuel logOut lenOut
        logPtr <- peek logOut
        logLen <- peek lenOut
        bytes <-
          if logPtr == nullPtr
            then pure BS.empty
            else BS.packCStringLen (castPtr logPtr, fromIntegral logLen)
        c_free_log logPtr
        pure $ case answer of
          0 -> (events bytes, Completed)
          1 -> (events bytes, OutOfFuel)
          2 -> (events bytes, Trapped)
          _ -> ([], Failed (BC.unpack bytes))

-- | The log: @S n@ for a work item that began, and @R ok length title@ for
-- a check, each on a line. A title is counted in bytes, so it may hold
-- anything.
events :: BS.ByteString -> [Event]
events bytes = case BC.uncons bytes of
  Just ('S', rest) ->
    let (number, after) = BC.break (== '\n') (BC.drop 1 rest)
     in maybe [] (\(n, _) -> Started n : events (BC.drop 1 after)) (BC.readInt number)
  Just ('R', rest) -> case BC.words (BC.takeWhile (/= '\n') (BC.take 40 rest)) of
    (ok : count : _)
      | Just (n, _) <- BC.readInt count ->
          let header = 1 + BC.length ok + 1 + BC.length count + 1
              title = BS.take n (BS.drop header rest)
           in Reported (ok == BC.pack "1") (TE.decodeUtf8With TE.lenientDecode title)
                : events (BS.drop (header + n + 1) rest)
    _ -> []
  _ -> []
