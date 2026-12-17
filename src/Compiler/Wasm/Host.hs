-- | The host side of the module: WASI, and printing an integer.
--
-- An unhandled operation is an import. The only one this host implements is
-- @print@, which writes a decimal line to standard output. Anything else
-- writes a marker line and traps, so the runner can say which operation had
-- no handler instead of only that something went wrong.
--
-- Memory is one page, laid out as:
--
-- > 0..3    the iovec base pointer
-- > 4..7    the iovec length
-- > 15      room for one byte in front of the line
-- > 16..63  the line to write
-- > 64..95  digits, in reverse, while a number is being formatted
-- > 100     where fd_write puts the count it wrote
-- > 128..255 a string on its way to a host that reads linear memory
-- > 256..263 where a host writes the pointer and length of a string it gives
-- >          back
-- > 1024..   the bump heap that @cabi_realloc@ hands out
--
-- The line starts at 16 and not at 8, because the iovec length field takes
-- bytes 4 to 7. A marker byte at 7 would be overwritten by it.
module Compiler.Wasm.Host (memory, wasi, marker, stringArea, returnArea) where

-- | The prefix of the line that says an operation reached no handler. The
-- number after it is the operation's runtime number.
marker :: String
marker = "!"

-- | One page, in both host modes.
--
-- A component with a string import needs it too, because the canonical ABI
-- reads a string out of linear memory and ours live in the GC heap.
-- | Where a string is put on its way out. Anything before this is the
-- printer's line buffer.
stringArea :: Int
stringArea = 128

-- | Eight bytes: a pointer and a length, written by whoever answers with a
-- string.
returnArea :: Int
returnArea = 256

-- | One page, in both host modes, with the allocator the canonical ABI
-- insists on.
--
-- A host that hands us a string writes it into our memory, and it asks
-- @cabi_realloc@ where. It only moves forward, and every call to an import
-- puts it back where it was afterwards, since what the call wrote is dead
-- by then. One call that needs more than the page has grows the memory.
memory :: String
memory =
  unlines
    [ "  (memory (export \"memory\") 1)",
      "  (global $heap (mut i32) (i32.const 1024))",
      -- A string flattens to two words. The call hands back the first and
      -- leaves the second here, and operands are read left to right, so the
      -- pair always belongs together.
      "  (global $lastLen (mut i32) (i32.const 0))",
      "  (func $lowerString (param $s (ref eq)) (result i32)",
      "    (local $at i32) (local $len i32)",
      "    (local.set $len (call $byteLength (local.get $s)))",
      "    (local.set $at (call $realloc (local.get $len)))",
      "    (drop (call $copyToMemory (local.get $s) (local.get $at)))",
      "    (global.set $lastLen (local.get $len))",
      "    (local.get $at))",
      -- A store with its value first, for a value whose writing can move
      -- the memory the address is in.
      "  (func $storeAfter (param $value i32) (param $at i32)",
      "    (i32.store (local.get $at) (local.get $value)))",
      "  (func $realloc (param $size i32) (result i32)",
      "    (call $cabi_realloc (i32.const 0) (i32.const 0) (i32.const 1)",
      "      (local.get $size)))",
      "  (func $cabi_realloc (export \"cabi_realloc\")",
      "    (param $old i32) (param $oldSize i32) (param $align i32)",
      "    (param $newSize i32) (result i32)",
      "    (local $at i32)",
      "    (global.set $heap",
      "      (i32.and (i32.add (global.get $heap) (i32.const 7)) (i32.const -8)))",
      "    (local.set $at (global.get $heap))",
      "    (global.set $heap (i32.add (global.get $heap) (local.get $newSize)))",
      -- memory.grow counts pages of 64KiB, and a page is 65536 bytes.
      "    (if (i32.gt_u (global.get $heap) (i32.shl (memory.size) (i32.const 16)))",
      "      (then (drop (memory.grow",
      "        (i32.sub",
      "          (i32.shr_u (i32.add (global.get $heap) (i32.const 65535)) (i32.const 16))",
      "          (memory.size))))))",
      "    (local.get $at))"
    ]

wasi :: String
wasi =
  unlines
    [ "  (import \"wasi_snapshot_preview1\" \"fd_write\"",
      "    (func $fd_write (param i32 i32 i32 i32) (result i32)))",
      "",
      -- Write the decimal form of a number at 16, then a newline. The digits
      -- come out backwards, so they are laid down at 64 and copied back.
      "  (func $format (param $n i32) (result i32)",
      "    (local $i i32) (local $negative i32) (local $out i32)",
      "    (local.set $i (i32.const 64))",
      "    (if (i32.lt_s (local.get $n) (i32.const 0))",
      "      (then",
      "        (local.set $negative (i32.const 1))",
      "        (local.set $n (i32.sub (i32.const 0) (local.get $n)))))",
      "    (if (i32.eqz (local.get $n))",
      "      (then",
      "        (i32.store8 (local.get $i) (i32.const 48))",
      "        (local.set $i (i32.add (local.get $i) (i32.const 1))))",
      "      (else",
      "        (block $done (loop $digits",
      "          (br_if $done (i32.eqz (local.get $n)))",
      "          (i32.store8 (local.get $i)",
      "            (i32.add (i32.const 48) (i32.rem_u (local.get $n) (i32.const 10))))",
      "          (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "          (local.set $n (i32.div_u (local.get $n) (i32.const 10)))",
      "          (br $digits)))))",
      "    (local.set $out (i32.const 16))",
      "    (if (local.get $negative)",
      "      (then",
      "        (i32.store8 (local.get $out) (i32.const 45))",
      "        (local.set $out (i32.add (local.get $out) (i32.const 1)))))",
      "    (block $copied (loop $reverse",
      "      (br_if $copied (i32.le_u (local.get $i) (i32.const 64)))",
      "      (local.set $i (i32.sub (local.get $i) (i32.const 1)))",
      "      (i32.store8 (local.get $out) (i32.load8_u (local.get $i)))",
      "      (local.set $out (i32.add (local.get $out) (i32.const 1)))",
      "      (br $reverse)))",
      "    (i32.store8 (local.get $out) (i32.const 10))",
      "    (i32.sub (i32.add (local.get $out) (i32.const 1)) (i32.const 16)))",
      "",
      "  (func $write (param $len i32)",
      "    (i32.store (i32.const 0) (i32.const 16))",
      "    (i32.store (i32.const 4) (local.get $len))",
      "    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1)",
      "      (i32.const 100))))",
      "",
      "  (func $print (param $n i32)",
      "    (call $write (call $format (local.get $n))))",
      "",
      "  (func $printString (param $s (ref eq))",
      "    (local $n i32)",
      "    (local.set $n (call $copyToMemory (local.get $s) (i32.const 16)))",
      "    (i32.store8 (i32.add (i32.const 16) (local.get $n)) (i32.const 10))",
      "    (call $write (i32.add (local.get $n) (i32.const 1))))",
      "",
      -- The marker line, then a trap. The runner turns it into the same
      -- message the other machines give.
      "  (func $unhandled (param $op i32)",
      "    (local $len i32)",
      "    (local.set $len (call $format (local.get $op)))",
      "    (i32.store8 (i32.const 15) (i32.const " <> show (fromEnum '!') <> "))",
      "    (i32.store (i32.const 0) (i32.const 15))",
      "    (i32.store (i32.const 4) (i32.add (local.get $len) (i32.const 1)))",
      "    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1)",
      "      (i32.const 100)))",
      "    (unreachable))"
    ]
