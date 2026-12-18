-- | The part of the module that is the same for every program.
--
-- The type group is the machine of "Compiler.Machine.Eval", written as GC
-- structs. A value, a closure, a captured continuation, and a frame that is
-- either a return frame or a handler mark.
--
-- The five functions are the steps that are not per-block: hand a value to
-- the continuation, apply a function, perform an operation, resume a
-- captured continuation, and copy one frame.
module Compiler.Wasm.Runtime (types, helpers) where

import Compiler.Wasm.Floats (floatHelpers)

-- | The recursive type group.
--
-- Every value is a @(ref eq)@. A scalar is an @i31ref@ when it fits in 31
-- bits, which a bool and a unit always do and an int nearly always does, so
-- a scalar is not an allocation. An int that does not fit is a @$Num@. The
-- typechecker already proved which of int, bool and unit a value is, so
-- nothing needs a runtime tag: false is 0 and unit is 0.
--
-- One int has one form: an i31 when it fits and a @$Num@ only when it does
-- not. So two equal ints are either two equal i31s or two @$Num@s, and never
-- one of each.
--
-- @$Code@ is the signature of every block that takes one argument, so any
-- such block can @return_call_ref@ any other. The four registers are its
-- parameters, and only the block that finds a null continuation returns.
-- A closure of more parameters has the same signature with the others after
-- it: @$Code2@ here, and one for each larger count the program uses from
-- "Compiler.Wasm.Emit".
types :: String
types =
  unlines
    [ "  (rec",
      "    (type $Value (sub (struct)))",
      "    (type $Num (sub $Value (struct (field $v i32))))",
      -- A float is a box of one f64. See "Compiler.Wasm.Floats".
      "    (type $Flt (sub $Value (struct (field $f f64))))",
      "    (type $I64 (sub $Value (struct (field $w i64))))",
      -- A big whole number, in 32-bit limbs, the lowest first.
      "    (type $Big (array (mut i32)))",
      -- A string is a GC array of bytes. Nothing about it lives in linear
      -- memory, which is what makes the boundary cost real: getting one out
      -- to a host means copying it byte by byte.
      "    (type $Bytes (array (mut i8)))",
      -- A string is a view of bytes: where it starts in them, how many it
      -- has, and a cursor when they are not all ASCII. Nothing writes to the
      -- bytes once they are made, so take and drop share them and copy
      -- nothing. In an ASCII string a character is a byte, so length, take
      -- and drop need no scan for where characters start, and a null cursor
      -- says so.
      --
      -- In any other string, finding character number n is a scan. The
      -- cursor holds the last character number $charOffset found, and where
      -- that character starts. The next scan starts from it, so reading the
      -- characters of a string in order costs a step each, not a scan from
      -- the start each. The cursor is a cache and nothing else: every
      -- position it holds is a true one, so no answer depends on it.
      --
      -- The cursor is a struct of its own, so an ASCII string, which needs
      -- none, is the size it always was. Each string has its own, so a
      -- program that reads two strings in turn keeps both linear, which one
      -- cursor for the whole program would not.
      "    (type $Cursor (struct (field $atChar (mut i32)) (field $atByte (mut i32))))",
      --
      -- Bytes may run on past the strings that use them, as room to grow
      -- into, the way an array's slots do. Then $room says how many of the
      -- bytes some string holds, for every string that shares them, and ++
      -- writes in place when the string on its left ends there. No string
      -- can see a byte past its own end, so none changes. A null $room says
      -- the bytes have no room: a literal's, and a host's.
      "    (type $Str (sub $Value (struct (field $bytes (ref $Bytes)) (field $start i32)",
      "                                   (field $len i32) (field $cursor (ref null $Cursor))",
      "                                   (field $room (ref null $Room)))))",
      -- A record is one array: its labels first, as small integers, then
      -- its values in label order. A field of a closed record is read by
      -- position; one of a record whose type is still open is found by
      -- looking at the labels.
      --
      -- A variant is one array too: which case it is, as an i31, then what
      -- it carries. When the case is declared to carry a closed record, the
      -- record's values come straight after the tag and there is no record
      -- at all. Every other case carries its payload as the one element
      -- after the tag. Two variants with the same tag are laid out the same
      -- way, so everything after the tag compares by position.
      --
      -- Neither is an $Env, though all three hold the same kind of element:
      -- types declared apart in one group are different types.
      "    (type $Variant (array (ref eq)))",
      -- An array is a view of slots: the first $len of $items. The slots may
      -- run on past $len, as room to grow into, and arrays may share them.
      -- Its $room says how many of the slots some array holds, for every
      -- array that shares them.
      --
      -- So push writes in place when the array ends where the used slots
      -- end and there is a free slot after it: no array can see that slot,
      -- because each sees only its own $len. Otherwise it copies into slots
      -- twice as many as it needs. A run of pushes is then linear, where a
      -- copy every time made it quadratic. append does the same. Nothing
      -- writes a slot that an array can see, so an array still never
      -- changes, and a continuation resumed twice sees the same one twice.
      "    (type $Items (array (mut (ref eq))))",
      "    (type $Room (struct (field $used (mut i32))))",
      "    (type $Array (struct (field $items (ref $Items)) (field $len i32) (field $room (ref $Room))))",
      "    (type $Labels (array i32))",
      "    (type $Record (array (ref eq)))",
      "    (type $Env (array (ref eq)))",
      "    (type $Code (func (param (ref eq))         ;; param",
      "                      (param (ref null eq))    ;; self",
      "                      (param (ref null eq))    ;; cont",
      "                      (param (ref $Env))           ;; env",
      "                      (param (ref null $Frame))    ;; k",
      "                      (result (ref eq))))",
      "    (type $Closure (sub $Value (struct (field $code (ref $Code))",
      "                                       (field $env (ref $Env)))))",
      "    (type $Code2 (func (param (ref eq)) (param (ref null eq)) (param (ref null eq))",
      "                       (param (ref $Env)) (param (ref null $Frame)) (param (ref eq))",
      "                       (result (ref eq))))",
      "    (type $Closure2 (sub $Value (struct (field $code (ref $Code2))",
      "                                        (field $env (ref $Env)))))",
      -- A captured continuation is the frames from the head down to the mark
      -- that caught it, the mark included. The search has to find that mark
      -- anyway, and nothing has to count the frames on the way.
      "    (type $Cont (sub $Value (struct (field $head (ref null $Frame))",
      "                                    (field $mark (ref $Mark)))))",
      -- \$inplace says how a perform runs the clause. 0: it captures the
      -- continuation. 1: it runs in place, answers to the perform's
      -- continuation and is given no captured one. See "Compiler.Core.Resume".
      -- 2: it never reads its continuation, so none is captured, and it
      -- answers past its handler as a clause that captures does.
      "    (type $Clause (struct (field $op i32)",
      "                          (field $code (ref $Code))",
      "                          (field $env (ref $Env))",
      "                          (field $inplace i32)))",
      "    (type $Clauses (array (ref $Clause)))",
      "    (type $Frames (array (mut (ref null $Frame))))",
      -- Every frame knows the nearest mark below it, so a perform visits
      -- marks and never the return frames between them. A deep recursion
      -- under a handler would otherwise make every perform as slow as the
      -- recursion is deep.
      "    (type $Frame (sub (struct (field $tag i32)",
      "                              (field $next (ref null $Frame))",
      "                              (field $handler (ref null $Mark)))))",
      "    (type $Return (sub $Frame (struct (field $tag i32)",
      "                                      (field $next (ref null $Frame))",
      "                                      (field $handler (ref null $Mark))",
      "                                      (field $code (ref $Code))",
      "                                      (field $env (ref $Env)))))",
      "    (type $Mark (sub $Frame (struct (field $tag i32)",
      "                                    (field $next (ref null $Frame))",
      "                                    (field $handler (ref null $Mark))",
      "                                    (field $effect i32)",
      "                                    (field $rcode (ref $Code))",
      "                                    (field $renv (ref $Env))",
      "                                    (field $clauses (ref $Clauses))",
      -- What the handler holds now. Null when it holds nothing.
      --
      -- A clause run in place writes it, which is the one change a frame
      -- ever sees, and only while no captured continuation holds the mark:
      -- \$shared says one may. Then the frames up to it are copied instead,
      -- and the copy holds the new value.
      "                                    (field $state (mut (ref null eq)))",
      "                                    (field $shared (mut i32))))))"
    ]

-- | The steps that are not per-block.
--
-- Tag 0 is a return frame and tag 1 is a handler mark. Every jump between
-- blocks is a @return_call@, so the native stack never grows.
helpers :: String
helpers =
  (<> floatHelpers) . unlines $
    [ -- How many bytes of Wasm stack the pure calls under way may be using.
      -- See 'BPureCall'.
      "  (global $depth (mut i32) (i32.const 0))",
      "",
      -- Hand a value to the continuation. An empty one ends the program; a
      -- return frame runs its block; a mark pops and runs the return clause.
      "  (func $ret (param $v (ref eq)) (param $k (ref null $Frame))",
      "        (result (ref eq))",
      "    (local $f (ref $Frame))",
      "    (local $r (ref $Return))",
      "    (local $m (ref $Mark))",
      "    (if (ref.is_null (local.get $k)) (then (return (local.get $v))))",
      "    (local.set $f (ref.as_non_null (local.get $k)))",
      "    (if (i32.eqz (struct.get $Frame $tag (local.get $f)))",
      "      (then",
      "        (local.set $r (ref.cast (ref $Return) (local.get $f)))",
      "        (return_call_ref $Code",
      "          (local.get $v)",
      "          (ref.null eq)",
      "          (ref.null eq)",
      "          (struct.get $Return $env (local.get $r))",
      "          (struct.get $Frame $next (local.get $f))",
      "          (struct.get $Return $code (local.get $r)))))",
      "    (local.set $m (ref.cast (ref $Mark) (local.get $f)))",
      -- A return clause is no closure, so what it holds goes where its self
      -- would. See 'OState'.
      "    (return_call_ref $Code",
      "      (local.get $v)",
      "      (struct.get $Mark $state (local.get $m))",
      "      (ref.null eq)",
      "      (struct.get $Mark $renv (local.get $m))",
      "      (struct.get $Frame $next (local.get $f))",
      "      (struct.get $Mark $rcode (local.get $m))))",
      "",
      -- Apply a function value. A closure enters its block; a captured
      -- continuation is put back on top of the current one.
      -- The cost of a boundary, in full. A string lives in the GC heap, and
      -- fd_write reads linear memory, so every byte is copied across by hand.
      -- There is no instruction that does it.
      "  (func $copyToMemory (param $s (ref eq)) (param $at i32) (result i32)",
      "    (local $str (ref $Str)) (local $b (ref $Bytes)) (local $from i32) (local $i i32) (local $n i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $from (struct.get $Str $start (local.get $str)))",
      "    (local.set $n (struct.get $Str $len (local.get $str)))",
      "    (block $done (loop $byte",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $n)))",
      "      (i32.store8 (i32.add (local.get $at) (local.get $i))",
      "        (array.get_u $Bytes (local.get $b) (i32.add (local.get $from) (local.get $i))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $byte)))",
      "    (local.get $n))",
      "",
      "  (func $byteLength (param $s (ref eq)) (result i32)",
      "    (struct.get $Str $len (ref.cast (ref $Str) (local.get $s))))",
      "",
      -- i32.div_s traps on a zero divisor, and the language answers zero, so
      -- the divisor is tested before the instruction runs. take and drop
      -- clamp for the same reason: the language answers an edge rather than
      -- stopping, so there is no runtime error for a machine to report.
      "  (func $divide (param $a i32) (param $b i32) (result i32)",
      "    (if (result i32) (i32.eqz (local.get $b))",
      "      (then (i32.const 0))",
      "      (else (i32.div_s (local.get $a) (local.get $b)))))",
      "",
      -- An Int64 does what an int does, in 64 bits. The least value over -1
      -- is past the range, where i64.div_s traps, so it wraps to itself.
      "  (func $unboxInt64 (param $x (ref eq)) (result i64)",
      "    (struct.get $I64 $w (ref.cast (ref $I64) (local.get $x))))",
      "",
      "  (func $divide64 (param $a i64) (param $b i64) (result i64)",
      "    (if (result i64) (i64.eqz (local.get $b))",
      "      (then (i64.const 0))",
      "      (else (if (result i64) (i64.eq (local.get $b) (i64.const -1))",
      "        (then (i64.sub (i64.const 0) (local.get $a)))",
      "        (else (i64.div_s (local.get $a) (local.get $b)))))))",
      "",
      "  (func $remainder64 (param $a i64) (param $b i64) (result i64)",
      "    (if (result i64) (i64.eqz (local.get $b))",
      "      (then (local.get $a))",
      "      (else (if (result i64) (i64.eq (local.get $b) (i64.const -1))",
      "        (then (i64.const 0))",
      "        (else (i64.rem_s (local.get $a) (local.get $b)))))))",
      "",
      -- The digits from the end of twenty bytes, which hold the longest:
      -- a sign and nineteen digits. The magnitude is unsigned, so the least
      -- value, its own negation, is 2^63 there.
      "  (func $showInt64 (param $n i64) (result (ref eq))",
      "    (local $b (ref $Bytes)) (local $out (ref $Bytes)) (local $i i32) (local $u i64)",
      "    (local.set $b (array.new $Bytes (i32.const 0) (i32.const 20)))",
      "    (local.set $i (i32.const 20))",
      "    (local.set $u (local.get $n))",
      "    (if (i64.lt_s (local.get $n) (i64.const 0))",
      "      (then (local.set $u (i64.sub (i64.const 0) (local.get $n)))))",
      "    (loop $digit",
      "      (local.set $i (i32.sub (local.get $i) (i32.const 1)))",
      "      (array.set $Bytes (local.get $b) (local.get $i)",
      "        (i32.add (i32.const 48) (i32.wrap_i64 (i64.rem_u (local.get $u) (i64.const 10)))))",
      "      (local.set $u (i64.div_u (local.get $u) (i64.const 10)))",
      "      (br_if $digit (i64.ne (local.get $u) (i64.const 0))))",
      "    (if (i64.lt_s (local.get $n) (i64.const 0))",
      "      (then",
      "        (local.set $i (i32.sub (local.get $i) (i32.const 1)))",
      "        (array.set $Bytes (local.get $b) (local.get $i) (i32.const 45))))",
      "    (local.set $out (array.new $Bytes (i32.const 0) (i32.sub (i32.const 20) (local.get $i))))",
      "    (array.copy $Bytes $Bytes (local.get $out) (i32.const 0) (local.get $b) (local.get $i)",
      "      (i32.sub (i32.const 20) (local.get $i)))",
      "    (call $asciiString (local.get $out) (i32.sub (i32.const 20) (local.get $i))))",
      "",
      -- to_int's rule, in 64 bits. The magnitude is kept unsigned and checked
      -- before each digit, so it never wraps: up to 2^63 for a negative
      -- number, and one less for any other.
      "  (func $parseInt64 (param $s (ref eq)) (param $some i32) (param $none i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str)) (local $b (ref $Bytes)) (local $i i32) (local $end i32)",
      "    (local $negative i32) (local $c i32) (local $n i64)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $i (struct.get $Str $start (local.get $str)))",
      "    (local.set $end (i32.add (local.get $i) (struct.get $Str $len (local.get $str))))",
      "    (block $none",
      "      (if (i32.lt_u (local.get $i) (local.get $end))",
      "        (then (if (i32.eq (array.get_u $Bytes (local.get $b) (local.get $i)) (i32.const 45))",
      "          (then",
      "            (local.set $negative (i32.const 1))",
      "            (local.set $i (i32.add (local.get $i) (i32.const 1)))))))",
      "      (br_if $none (i32.ge_u (local.get $i) (local.get $end)))",
      "      (block $done (loop $scan",
      "        (br_if $done (i32.ge_u (local.get $i) (local.get $end)))",
      "        (local.set $c (i32.sub (array.get_u $Bytes (local.get $b) (local.get $i)) (i32.const 48)))",
      "        (br_if $none (i32.gt_u (local.get $c) (i32.const 9)))",
      "        (br_if $none (i64.gt_u (local.get $n) (i64.const 922337203685477580)))",
      "        (local.set $n (i64.add (i64.mul (local.get $n) (i64.const 10))",
      "          (i64.extend_i32_u (local.get $c))))",
      "        (br_if $none (i64.gt_u (local.get $n) (i64.const -9223372036854775808)))",
      "        (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "        (br $scan)))",
      "      (if (local.get $negative)",
      "        (then (local.set $n (i64.sub (i64.const 0) (local.get $n))))",
      "        (else (br_if $none (i64.gt_u (local.get $n) (i64.const 9223372036854775807)))))",
      "      (return (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "        (struct.new $I64 (local.get $n)))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))",
      "",
      -- The remainder by zero is what was divided, so that a = (a / b) * b +
      -- a % b whatever b is.
      "  (func $remainder (param $a i32) (param $b i32) (result i32)",
      "    (if (result i32) (i32.eqz (local.get $b))",
      "      (then (local.get $a))",
      "      (else (i32.rem_s (local.get $a) (local.get $b)))))",
      "",
      -- @length@, @take@ and @drop@ count characters, not bytes. A byte is
      -- a UTF-8 continuation byte when its top two bits are 10, and every
      -- other byte starts one character. Counting bytes instead would let
      -- @take@ cut a character in half, and half a character is not a
      -- string a component may hand across the boundary.
      -- A cursor for a new string: none when its bytes are all ASCII, and
      -- one at its start when they are not.
      "  (func $cursorFor (param $ascii i32) (result (ref null $Cursor))",
      "    (if (result (ref null $Cursor)) (local.get $ascii)",
      "      (then (ref.null $Cursor))",
      "      (else (struct.new $Cursor (i32.const 0) (i32.const 0)))))",
      "",
      "  (func $charLength (param $s (ref eq)) (result i32)",
      "    (local $str (ref $Str)) (local $b (ref $Bytes)) (local $i i32) (local $end i32) (local $n i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (if (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "      (then (return (struct.get $Str $len (local.get $str)))))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $i (struct.get $Str $start (local.get $str)))",
      "    (local.set $end (i32.add (local.get $i) (struct.get $Str $len (local.get $str))))",
      "    (block $done (loop $scan",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $end)))",
      "      (if (i32.ne",
      "            (i32.and (array.get_u $Bytes (local.get $b) (local.get $i))",
      "              (i32.const 192))",
      "            (i32.const 128))",
      "        (then (local.set $n (i32.add (local.get $n) (i32.const 1)))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $scan)))",
      "    (local.get $n))",
      "",
      -- Where character number @$n@ starts. A count past the end answers the
      -- length and a count below zero answers zero, which is how @take@ and
      -- @drop@ clamp instead of failing.
      --
      -- The scan starts at the string's cursor, or at its start when that is
      -- nearer. A character before the cursor is found by walking back from
      -- it: one byte back, then back over continuation bytes, is one
      -- character. The answer becomes the cursor.
      "  (func $charOffset (param $str (ref $Str)) (param $n i32) (result i32)",
      "    (if (i32.lt_s (local.get $n) (i32.const 0))",
      "      (then (return (i32.const 0))))",
      "    (if (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "      (then (return (select (local.get $n) (struct.get $Str $len (local.get $str))",
      "        (i32.lt_s (local.get $n) (struct.get $Str $len (local.get $str)))))))",
      "    (call $scanTo (local.get $str) (local.get $n)))",
      "",
      -- The scan for a string that is not all ASCII, from its cursor.
      "  (func $scanTo (param $str (ref $Str)) (param $n i32) (result i32)",
      "    (local $b (ref $Bytes)) (local $i i32) (local $end i32) (local $seen i32) (local $from i32)",
      "    (local $cursor (ref $Cursor))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $from (struct.get $Str $start (local.get $str)))",
      "    (local.set $end (i32.add (local.get $from) (struct.get $Str $len (local.get $str))))",
      "    (local.set $cursor (ref.as_non_null (struct.get $Str $cursor (local.get $str))))",
      "    (local.set $seen (struct.get $Cursor $atChar (local.get $cursor)))",
      "    (local.set $i (i32.add (local.get $from) (struct.get $Cursor $atByte (local.get $cursor))))",
      "    (if (i32.lt_s (local.get $n) (local.get $seen))",
      "      (then",
      "        (if (i32.lt_s (local.get $n) (i32.sub (local.get $seen) (local.get $n)))",
      "          (then",
      "            (local.set $seen (i32.const 0))",
      "            (local.set $i (local.get $from)))",
      "          (else",
      "            (block $back (loop $character",
      "              (br_if $back (i32.le_s (local.get $seen) (local.get $n)))",
      "              (local.set $i (i32.sub (local.get $i) (i32.const 1)))",
      "              (block $stepped (loop $continuation",
      "                (br_if $stepped (i32.le_u (local.get $i) (local.get $from)))",
      "                (br_if $stepped (i32.ne",
      "                  (i32.and (array.get_u $Bytes (local.get $b) (local.get $i))",
      "                    (i32.const 192))",
      "                  (i32.const 128)))",
      "                (local.set $i (i32.sub (local.get $i) (i32.const 1)))",
      "                (br $continuation)))",
      "              (local.set $seen (i32.sub (local.get $seen) (i32.const 1)))",
      "              (br $character)))))))",
      "    (block $done (loop $character",
      "      (br_if $done (i32.ge_s (local.get $seen) (local.get $n)))",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $end)))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (block $stepped (loop $continuation",
      "        (br_if $stepped (i32.ge_u (local.get $i) (local.get $end)))",
      "        (br_if $stepped (i32.ne",
      "          (i32.and (array.get_u $Bytes (local.get $b) (local.get $i))",
      "            (i32.const 192))",
      "          (i32.const 128)))",
      "        (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "        (br $continuation)))",
      "      (local.set $seen (i32.add (local.get $seen) (i32.const 1)))",
      "      (br $character)))",
      "    (struct.set $Cursor $atChar (local.get $cursor) (local.get $seen))",
      "    (struct.set $Cursor $atByte (local.get $cursor) (i32.sub (local.get $i) (local.get $from)))",
      "    (i32.sub (local.get $i) (local.get $from)))",
      "",
      -- The bytes from @$from@ up to @$to@, as a new string.
      -- take and drop are a view of the same bytes. Nothing changes bytes once
      -- they are made, so sharing them is safe.
      "  (func $takeChars (param $s (ref eq)) (param $n i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str))",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (struct.new $Str (struct.get $Str $bytes (local.get $str))",
      "      (struct.get $Str $start (local.get $str))",
      "      (call $charOffset (local.get $str) (local.get $n))",
      "      (if (result (ref null $Cursor)) (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "        (then (ref.null $Cursor))",
      "        (else (struct.new $Cursor (i32.const 0) (i32.const 0))))",
      "      (struct.get $Str $room (local.get $str))))",
      "",
      "  (func $dropChars (param $s (ref eq)) (param $n i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str)) (local $off i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (local.set $off (call $charOffset (local.get $str) (local.get $n)))",
      "    (struct.new $Str (struct.get $Str $bytes (local.get $str))",
      "      (i32.add (struct.get $Str $start (local.get $str)) (local.get $off))",
      "      (i32.sub (struct.get $Str $len (local.get $str)) (local.get $off))",
      "      (if (result (ref null $Cursor)) (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "        (then (ref.null $Cursor))",
      "        (else (struct.new $Cursor (i32.const 0) (i32.const 0))))",
      "      (struct.get $Str $room (local.get $str))))",
      "",
      -- @char_at@. Some of character $i, as its number, or None. In an ASCII
      -- string the character is the byte. In any other, $charOffset finds
      -- where it starts, from the string's cursor, and its bytes are read as
      -- UTF-8. Nothing here makes a string.
      "  (func $charAt (param $s (ref eq)) (param $i i32) (param $some i32) (param $none i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str)) (local $off i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (if (i32.ge_u (local.get $i) (struct.get $Str $len (local.get $str)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))))",
      "    (if (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "        (ref.i31 (array.get_u $Bytes (struct.get $Str $bytes (local.get $str))",
      "          (i32.add (struct.get $Str $start (local.get $str)) (local.get $i))))))))",
      "    (local.set $off (call $charOffset (local.get $str) (local.get $i)))",
      "    (if (i32.ge_u (local.get $off) (struct.get $Str $len (local.get $str)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "      (ref.i31 (call $decodeAt (struct.get $Str $bytes (local.get $str))",
      "        (i32.add (struct.get $Str $start (local.get $str)) (local.get $off))))))",
      "",
      -- What @char_at@ answers, as a number: the character's, or -1 when
      -- there is none. The emitter uses this when a match takes the option
      -- apart at once, so no option is built.
      "  (func $charCode (param $s (ref eq)) (param $i i32) (result i32)",
      "    (local $str (ref $Str)) (local $off i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (if (i32.ge_u (local.get $i) (struct.get $Str $len (local.get $str)))",
      "      (then (return (i32.const -1))))",
      "    (if (ref.is_null (struct.get $Str $cursor (local.get $str)))",
      "      (then (return (array.get_u $Bytes (struct.get $Str $bytes (local.get $str))",
      "        (i32.add (struct.get $Str $start (local.get $str)) (local.get $i))))))",
      "    (local.set $off (call $charOffset (local.get $str) (local.get $i)))",
      "    (if (i32.ge_u (local.get $off) (struct.get $Str $len (local.get $str)))",
      "      (then (return (i32.const -1))))",
      "    (call $decodeAt (struct.get $Str $bytes (local.get $str))",
      "      (i32.add (struct.get $Str $start (local.get $str)) (local.get $off))))",
      "",
      -- The number of the UTF-8 character that starts at byte $at. Its first
      -- byte says how many follow: none below 0x80, one below 0xE0, two
      -- below 0xF0, and three otherwise. Each one that follows holds six bits.
      "  (func $decodeAt (param $b (ref $Bytes)) (param $at i32) (result i32)",
      "    (local $first i32) (local $n i32) (local $more i32)",
      "    (local.set $first (array.get_u $Bytes (local.get $b) (local.get $at)))",
      "    (if (i32.lt_u (local.get $first) (i32.const 0x80)) (then (return (local.get $first))))",
      "    (if (i32.lt_u (local.get $first) (i32.const 0xE0))",
      "      (then (local.set $n (i32.and (local.get $first) (i32.const 0x1F))) (local.set $more (i32.const 1)))",
      "      (else (if (i32.lt_u (local.get $first) (i32.const 0xF0))",
      "        (then (local.set $n (i32.and (local.get $first) (i32.const 0x0F))) (local.set $more (i32.const 2)))",
      "        (else (local.set $n (i32.and (local.get $first) (i32.const 0x07))) (local.set $more (i32.const 3))))))",
      "    (block $done (loop $next",
      "      (br_if $done (i32.eqz (local.get $more)))",
      "      (local.set $at (i32.add (local.get $at) (i32.const 1)))",
      "      (local.set $n (i32.or (i32.shl (local.get $n) (i32.const 6))",
      "        (i32.and (array.get_u $Bytes (local.get $b) (local.get $at)) (i32.const 0x3F))))",
      "      (local.set $more (i32.sub (local.get $more) (i32.const 1)))",
      "      (br $next)))",
      "    (local.get $n))",
      "",
      -- @from_code@. Some of the character with number $n, or None when no
      -- character has it. 'Compiler.Types.isCharCode' is the same rule.
      "  (func $fromCode (param $n i32) (param $some i32) (param $none i32) (result (ref eq))",
      "    (if (i32.or (i32.gt_u (local.get $n) (i32.const 0x10FFFF))",
      "          (i32.eq (i32.and (local.get $n) (i32.const 0xFFFFF800)) (i32.const 0xD800)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $some)) (ref.i31 (local.get $n))))",
      "",
      -- @show_char@. The one character as UTF-8: one byte below 0x80, two
      -- below 0x800, three below 0x10000, and four otherwise.
      "  (func $showChar (param $c i32) (result (ref eq))",
      -- Nullable, because Wasm counts a local as set only in the branch that
      -- sets it.
      "    (local $b (ref null $Bytes))",
      "    (if (i32.lt_u (local.get $c) (i32.const 0x80))",
      "      (then (return (struct.new $Str (array.new_fixed $Bytes 1 (local.get $c)) (i32.const 0) (i32.const 1)",
      "        (ref.null $Cursor) (ref.null $Room)))))",
      "    (if (i32.lt_u (local.get $c) (i32.const 0x800))",
      "      (then (local.set $b (array.new_fixed $Bytes 2",
      "        (i32.or (i32.const 0xC0) (i32.shr_u (local.get $c) (i32.const 6)))",
      "        (i32.or (i32.const 0x80) (i32.and (local.get $c) (i32.const 0x3F))))))",
      "      (else (if (i32.lt_u (local.get $c) (i32.const 0x10000))",
      "        (then (local.set $b (array.new_fixed $Bytes 3",
      "          (i32.or (i32.const 0xE0) (i32.shr_u (local.get $c) (i32.const 12)))",
      "          (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $c) (i32.const 6)) (i32.const 0x3F)))",
      "          (i32.or (i32.const 0x80) (i32.and (local.get $c) (i32.const 0x3F))))))",
      "        (else (local.set $b (array.new_fixed $Bytes 4",
      "          (i32.or (i32.const 0xF0) (i32.shr_u (local.get $c) (i32.const 18)))",
      "          (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $c) (i32.const 12)) (i32.const 0x3F)))",
      "          (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $c) (i32.const 6)) (i32.const 0x3F)))",
      "          (i32.or (i32.const 0x80) (i32.and (local.get $c) (i32.const 0x3F)))))))))",
      "    (struct.new $Str (ref.as_non_null (local.get $b)) (i32.const 0) (array.len (local.get $b))",
      "      (struct.new $Cursor (i32.const 0) (i32.const 0)) (ref.null $Room)))",
      "",
      -- Read a string back out of linear memory. The other half of
      -- @$copyToMemory@: a host answers in bytes, and a value has to be a GC
      -- array before anything here can hold it.
      "  (func $fromMemory (param $at i32) (param $len i32) (result (ref eq))",
      "    (local $b (ref $Bytes)) (local $i i32) (local $byte i32) (local $high i32)",
      "    (local.set $b (array.new_default $Bytes (local.get $len)))",
      "    (block $done (loop $byte",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $len)))",
      "      (local.set $byte (i32.load8_u (i32.add (local.get $at) (local.get $i))))",
      "      (local.set $high (i32.or (local.get $high) (local.get $byte)))",
      "      (array.set $Bytes (local.get $b) (local.get $i) (local.get $byte))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $byte)))",
      "    (struct.new $Str (local.get $b) (i32.const 0) (local.get $len)",
      "      (call $cursorFor (i32.lt_u (local.get $high) (i32.const 128)))",
      "      (ref.null $Room)))",
      "",
      -- Find one field. The label list is short, so a scan is honest.
      "  (func $field (param $r (ref eq)) (param $label i32)",
      "        (result (ref eq))",
      "    (local $rec (ref $Record)) (local $labels (ref $Labels)) (local $i i32)",
      "    (local.set $rec (ref.cast (ref $Record) (local.get $r)))",
      "    (local.set $labels (ref.cast (ref $Labels) (array.get $Record (local.get $rec) (i32.const 0))))",
      "    (block $missing (loop $look",
      "      (br_if $missing (i32.ge_u (local.get $i) (array.len (local.get $labels))))",
      "      (if (i32.eq (array.get $Labels (local.get $labels) (local.get $i))",
      "                  (local.get $label))",
      "        (then (return (array.get $Record (local.get $rec)",
      "          (i32.add (local.get $i) (i32.const 1))))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $look)))",
      "    (unreachable))",
      "",
      -- @++@. A fresh array, then both halves copied into it.
      -- @++@. In place when the left string ends where the used bytes end
      -- and the right one fits after it. Otherwise into new bytes. Those
      -- are twice as many as the two need when the left string came from
      -- ++ itself, so that the next ++ onto the answer has room, and exactly
      -- as many otherwise. A run of ++ onto one string is then linear, where
      -- a copy every time made it quadratic, and a ++ done once costs what
      -- it did. Twice the bytes every time made a run of ++ on the left,
      -- which copies every time anyway, 1.6x slower. That still copies
      -- every time.
      "  (func $concat (param $a (ref eq)) (param $b (ref eq))",
      "        (result (ref eq))",
      "    (local $x (ref $Str)) (local $y (ref $Str)) (local $out (ref $Bytes))",
      "    (local $room (ref null $Room)) (local $end i32) (local $total i32) (local $ascii i32)",
      "    (local.set $x (ref.cast (ref $Str) (local.get $a)))",
      "    (local.set $y (ref.cast (ref $Str) (local.get $b)))",
      "    (if (i32.eqz (struct.get $Str $len (local.get $x))) (then (return (local.get $y))))",
      "    (if (i32.eqz (struct.get $Str $len (local.get $y))) (then (return (local.get $x))))",
      "    (local.set $total (i32.add (struct.get $Str $len (local.get $x)) (struct.get $Str $len (local.get $y))))",
      "    (local.set $ascii (i32.and (ref.is_null (struct.get $Str $cursor (local.get $x)))",
      "      (ref.is_null (struct.get $Str $cursor (local.get $y)))))",
      "    (local.set $room (struct.get $Str $room (local.get $x)))",
      "    (local.set $end (i32.add (struct.get $Str $start (local.get $x)) (struct.get $Str $len (local.get $x))))",
      "    (if (i32.eqz (ref.is_null (local.get $room)))",
      "      (then",
      "        (if (i32.and",
      "              (i32.eq (local.get $end) (struct.get $Room $used (ref.as_non_null (local.get $room))))",
      "              (i32.le_u (i32.add (local.get $end) (struct.get $Str $len (local.get $y)))",
      "                (array.len (struct.get $Str $bytes (local.get $x)))))",
      "          (then",
      "            (local.set $out (struct.get $Str $bytes (local.get $x)))",
      "            (array.copy $Bytes $Bytes (local.get $out) (local.get $end)",
      "              (struct.get $Str $bytes (local.get $y)) (struct.get $Str $start (local.get $y))",
      "              (struct.get $Str $len (local.get $y)))",
      "            (struct.set $Room $used (ref.as_non_null (local.get $room))",
      "              (i32.add (local.get $end) (struct.get $Str $len (local.get $y))))",
      "            (return (struct.new $Str (local.get $out) (struct.get $Str $start (local.get $x))",
      "              (local.get $total) (call $cursorFor (local.get $ascii)) (local.get $room)))))))",
      "    (local.set $out (array.new_default $Bytes",
      "      (select (i32.shl (local.get $total) (i32.const 1)) (local.get $total)",
      "        (i32.eqz (ref.is_null (local.get $room))))))",
      "    (array.copy $Bytes $Bytes (local.get $out) (i32.const 0)",
      "      (struct.get $Str $bytes (local.get $x)) (struct.get $Str $start (local.get $x))",
      "      (struct.get $Str $len (local.get $x)))",
      "    (array.copy $Bytes $Bytes (local.get $out) (struct.get $Str $len (local.get $x))",
      "      (struct.get $Str $bytes (local.get $y)) (struct.get $Str $start (local.get $y))",
      "      (struct.get $Str $len (local.get $y)))",
      "    (struct.new $Str (local.get $out) (i32.const 0) (local.get $total)",
      "      (call $cursorFor (local.get $ascii)) (struct.new $Room (local.get $total))))",
      "",
      -- @to_int@. Some of the number a string spells, or None. An optional
      -- minus, then one or more digits and nothing else, and the number has
      -- to fit in 32 bits. 'Compiler.Types.readInt' is the same rule. The
      -- magnitude is kept in an i64 and the scan stops once it is past
      -- 2^31, so a long run of digits cannot overflow it.
      "  (func $toInt (param $s (ref eq)) (param $some i32) (param $none i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str)) (local $b (ref $Bytes)) (local $i i32) (local $end i32)",
      "    (local $negative i32) (local $c i32) (local $n i64)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $i (struct.get $Str $start (local.get $str)))",
      "    (local.set $end (i32.add (local.get $i) (struct.get $Str $len (local.get $str))))",
      "    (block $none",
      "      (if (i32.lt_u (local.get $i) (local.get $end))",
      "        (then (if (i32.eq (array.get_u $Bytes (local.get $b) (local.get $i)) (i32.const 45))",
      "          (then",
      "            (local.set $negative (i32.const 1))",
      "            (local.set $i (i32.add (local.get $i) (i32.const 1)))))))",
      "      ;; At least one digit.",
      "      (br_if $none (i32.ge_u (local.get $i) (local.get $end)))",
      "      (block $done (loop $scan",
      "        (br_if $done (i32.ge_u (local.get $i) (local.get $end)))",
      "        (local.set $c (i32.sub (array.get_u $Bytes (local.get $b) (local.get $i)) (i32.const 48)))",
      "        ;; Unsigned, so a byte below '0' is a big number and fails too.",
      "        (br_if $none (i32.gt_u (local.get $c) (i32.const 9)))",
      "        (local.set $n (i64.add (i64.mul (local.get $n) (i64.const 10))",
      "          (i64.extend_i32_u (local.get $c))))",
      "        (br_if $none (i64.gt_u (local.get $n) (i64.const 2147483648)))",
      "        (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "        (br $scan)))",
      "      (if (local.get $negative)",
      "        (then (local.set $n (i64.sub (i64.const 0) (local.get $n))))",
      "        (else (br_if $none (i64.gt_s (local.get $n) (i64.const 2147483647)))))",
      "      (return (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "        (call $boxInt (i32.wrap_i64 (local.get $n))))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))",
      "",
      -- An array that holds every slot of $items.
      "  (func $newArray (param $items (ref $Items)) (param $len i32) (result (ref eq))",
      "    (struct.new $Array (local.get $items) (local.get $len) (struct.new $Room (local.get $len))))",
      "",
      -- The first $n slots of an array, copied into $cap new ones. The rest
      -- hold $fill, which no array sees.
      "  (func $grown (param $a (ref $Array)) (param $n i32) (param $cap i32) (param $fill (ref eq))",
      "        (result (ref $Items))",
      "    (local $out (ref $Items))",
      "    (local.set $out (array.new $Items (local.get $fill) (local.get $cap)))",
      "    (array.copy $Items $Items (local.get $out) (i32.const 0)",
      "      (struct.get $Array $items (local.get $a)) (i32.const 0) (local.get $n))",
      "    (local.get $out))",
      "",
      -- Whether $n more values can go in place after the array: it ends
      -- where the used slots end, and there are $n free slots after it.
      "  (func $roomFor (param $a (ref $Array)) (param $n i32) (result i32)",
      "    (local $len i32)",
      "    (local.set $len (struct.get $Array $len (local.get $a)))",
      "    (i32.and",
      "      (i32.eq (local.get $len)",
      "        (struct.get $Room $used (struct.get $Array $room (local.get $a))))",
      "      (i32.le_u (i32.add (local.get $len) (local.get $n))",
      "        (array.len (struct.get $Array $items (local.get $a))))))",
      "",
      -- @get@. Some of the value at the index, or None. The tags are the
      -- program's numbers for the two cases.
      "  (func $arrayGet (param $xs (ref eq)) (param $i i32) (param $some i32) (param $none i32)",
      "        (result (ref eq))",
      "    (local $a (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      -- One unsigned test covers both ends: a negative index is a big one.
      "    (if (i32.ge_u (local.get $i) (struct.get $Array $len (local.get $a)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "      (array.get $Items (struct.get $Array $items (local.get $a)) (local.get $i))))",
      "",
      -- What @get@ answers, as two values: 1 and the value at the index, or
      -- 0 and a filler. The emitter uses this when a match takes the option
      -- apart at once, so no option is built.
      "  (func $arrayElem (param $xs (ref eq)) (param $i i32) (result i32 (ref eq))",
      "    (local $a (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (if (i32.ge_u (local.get $i) (struct.get $Array $len (local.get $a)))",
      "      (then (return (i32.const 0) (ref.i31 (i32.const 0)))))",
      "    (i32.const 1)",
      "    (array.get $Items (struct.get $Array $items (local.get $a)) (local.get $i)))",
      "",
      -- @set@. A copy with one value changed, or the array itself when the
      -- index is not in it. Nothing changes an array, so that is safe.
      "  (func $arraySet (param $xs (ref eq)) (param $i i32) (param $v (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $out (ref $Items)) (local $len i32)",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $len (struct.get $Array $len (local.get $a)))",
      "    (if (i32.ge_u (local.get $i) (local.get $len))",
      "      (then (return (local.get $a))))",
      "    (local.set $out (call $grown (local.get $a) (local.get $len) (local.get $len) (local.get $v)))",
      "    (array.set $Items (local.get $out) (local.get $i) (local.get $v))",
      "    (call $newArray (local.get $out) (local.get $len)))",
      "",
      -- @push@. In place when there is room, and otherwise into twice the
      -- slots, so that the next pushes have room.
      "  (func $arrayPush (param $xs (ref eq)) (param $v (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $len i32) (local $items (ref $Items))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $len (struct.get $Array $len (local.get $a)))",
      "    (if (call $roomFor (local.get $a) (i32.const 1))",
      "      (then",
      "        (local.set $items (struct.get $Array $items (local.get $a)))",
      "        (array.set $Items (local.get $items) (local.get $len) (local.get $v))",
      "        (struct.set $Room $used (struct.get $Array $room (local.get $a))",
      "          (i32.add (local.get $len) (i32.const 1)))",
      "        (return (struct.new $Array (local.get $items) (i32.add (local.get $len) (i32.const 1))",
      "          (struct.get $Array $room (local.get $a))))))",
      "    (local.set $items (call $grown (local.get $a) (local.get $len)",
      "      (i32.add (i32.shl (local.get $len) (i32.const 1)) (i32.const 4)) (local.get $v)))",
      "    (struct.new $Array (local.get $items) (i32.add (local.get $len) (i32.const 1))",
      "      (struct.new $Room (i32.add (local.get $len) (i32.const 1)))))",
      "",
      -- @slice@. Each end is clamped to the array first, so the copy is
      -- never out of bounds.
      "  (func $arraySlice (param $xs (ref eq)) (param $from i32) (param $to i32)",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $out (ref $Items)) (local $n i32) (local $len i32)",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $len (struct.get $Array $len (local.get $a)))",
      "    (local.set $from (call $clamp (local.get $from) (local.get $len)))",
      "    (local.set $to (call $clamp (local.get $to) (local.get $len)))",
      "    (local.set $n (select (i32.sub (local.get $to) (local.get $from)) (i32.const 0)",
      "      (i32.gt_s (local.get $to) (local.get $from))))",
      "    (if (i32.eqz (local.get $n))",
      "      (then (return (call $newArray (array.new_fixed $Items 0) (i32.const 0)))))",
      "    (local.set $out (array.new $Items",
      "      (array.get $Items (struct.get $Array $items (local.get $a)) (local.get $from)) (local.get $n)))",
      "    (array.copy $Items $Items (local.get $out) (i32.const 0)",
      "      (struct.get $Array $items (local.get $a)) (local.get $from) (local.get $n))",
      "    (call $newArray (local.get $out) (local.get $n)))",
      "",
      "  (func $clamp (param $i i32) (param $length i32) (result i32)",
      "    (if (i32.lt_s (local.get $i) (i32.const 0)) (then (return (i32.const 0))))",
      "    (if (i32.gt_s (local.get $i) (local.get $length)) (then (return (local.get $length))))",
      "    (local.get $i))",
      "",
      -- @append@. The second array's values go after the first's: in place
      -- when there is room, the way push does, and otherwise into twice the
      -- slots. So a run of appends onto one array is linear too.
      "  (func $arrayAppend (param $xs (ref eq)) (param $ys (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $b (ref $Array)) (local $items (ref $Items))",
      "    (local $la i32) (local $lb i32) (local $total i32)",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $b (ref.cast (ref $Array) (local.get $ys)))",
      "    (local.set $la (struct.get $Array $len (local.get $a)))",
      "    (local.set $lb (struct.get $Array $len (local.get $b)))",
      "    (if (i32.eqz (local.get $la)) (then (return (local.get $b))))",
      "    (if (i32.eqz (local.get $lb)) (then (return (local.get $a))))",
      "    (local.set $total (i32.add (local.get $la) (local.get $lb)))",
      "    (if (call $roomFor (local.get $a) (local.get $lb))",
      "      (then",
      "        (local.set $items (struct.get $Array $items (local.get $a)))",
      "        (array.copy $Items $Items (local.get $items) (local.get $la)",
      "          (struct.get $Array $items (local.get $b)) (i32.const 0) (local.get $lb))",
      "        (struct.set $Room $used (struct.get $Array $room (local.get $a)) (local.get $total))",
      "        (return (struct.new $Array (local.get $items) (local.get $total)",
      "          (struct.get $Array $room (local.get $a))))))",
      "    (local.set $items (call $grown (local.get $a) (local.get $la)",
      "      (i32.shl (local.get $total) (i32.const 1))",
      "      (array.get $Items (struct.get $Array $items (local.get $a)) (i32.const 0))))",
      "    (array.copy $Items $Items (local.get $items) (local.get $la)",
      "      (struct.get $Array $items (local.get $b)) (i32.const 0) (local.get $lb))",
      "    (struct.new $Array (local.get $items) (local.get $total) (struct.new $Room (local.get $total))))",
      "",
      -- @repeat@. None at all for a count below one.
      "  (func $arrayRepeat (param $n i32) (param $v (ref eq)) (result (ref eq))",
      "    (local.set $n (select (local.get $n) (i32.const 0) (i32.gt_s (local.get $n) (i32.const 0))))",
      "    (call $newArray (array.new $Items (local.get $v) (local.get $n)) (local.get $n)))",
      "",
      -- @==@ on two strings. The length first, then the bytes.
      "  (func $bytesEqual (param $a (ref eq)) (param $b (ref eq))",
      "        (result i32)",
      "    (local $x (ref $Str)) (local $y (ref $Str)) (local $i i32) (local $n i32)",
      "    (local $xb (ref $Bytes)) (local $yb (ref $Bytes)) (local $xs i32) (local $ys i32)",
      -- A literal is one value wherever it is used, so a string is often
      -- compared with itself.
      "    (if (ref.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))",
      "    (local.set $x (ref.cast (ref $Str) (local.get $a)))",
      "    (local.set $y (ref.cast (ref $Str) (local.get $b)))",
      "    (local.set $n (struct.get $Str $len (local.get $x)))",
      "    (if (i32.ne (local.get $n) (struct.get $Str $len (local.get $y)))",
      "      (then (return (i32.const 0))))",
      "    (local.set $xb (struct.get $Str $bytes (local.get $x)))",
      "    (local.set $yb (struct.get $Str $bytes (local.get $y)))",
      "    (local.set $xs (struct.get $Str $start (local.get $x)))",
      "    (local.set $ys (struct.get $Str $start (local.get $y)))",
      "    (block $same (loop $next",
      "      (br_if $same (i32.ge_u (local.get $i) (local.get $n)))",
      "      (if (i32.ne (array.get_u $Bytes (local.get $xb) (i32.add (local.get $xs) (local.get $i)))",
      "                  (array.get_u $Bytes (local.get $yb) (i32.add (local.get $ys) (local.get $i))))",
      "        (then (return (i32.const 0))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $next)))",
      "    (i32.const 1))",
      "",
      -- An int as a value. See 'types' for why there are two forms.
      "  (func $boxInt (param $x i32) (result (ref eq))",
      "    (if (i32.eq (i32.shr_s (i32.shl (local.get $x) (i32.const 1)) (i32.const 1))",
      "                (local.get $x))",
      "      (then (return (ref.i31 (local.get $x)))))",
      "    (struct.new $Num (local.get $x)))",
      "",
      "  (func $unboxInt (param $x (ref eq)) (result i32)",
      "    (if (ref.test (ref i31) (local.get $x))",
      "      (then (return (i31.get_s (ref.cast (ref i31) (local.get $x))))))",
      "    (struct.get $Num $v (ref.cast (ref $Num) (local.get $x))))",
      "",
      -- @==@ on a record or a variant walks the value. On anything else the
      -- emitter knows the type and compares directly, so this is reached only
      -- for a field or a payload inside one. The typechecker has said the two
      -- sides are one type, so a record meets a record and a variant meets a
      -- variant, and two records of one type carry their fields in the same
      -- order. So the fields are compared by position and the labels need no
      -- second scan.
      "  (func $same (param $a (ref eq)) (param $b (ref eq)) (result i32)",
      "    (local $ra (ref $Record)) (local $rb (ref $Record)) (local $i i32)",
      "    (local $va (ref $Variant)) (local $vb (ref $Variant))",
      "    (local $xa (ref $Array)) (local $xb (ref $Array))",
      -- Most fields are small ints, bools, characters or tags, which are
      -- i31s, so that test comes first. An int is an i31 whenever it fits,
      -- so an i31 is equal only to the same i31.
      "    (if (ref.test (ref i31) (local.get $a))",
      "      (then (return (ref.eq (local.get $a) (local.get $b)))))",
      -- A value is equal to itself, as a case that carries nothing is when
      -- it is the one global for that case. Not a float: NaN is equal to
      -- nothing.
      "    (if (ref.eq (local.get $a) (local.get $b))",
      "      (then (if (i32.eqz (ref.test (ref $Flt) (local.get $a)))",
      "        (then (return (i32.const 1))))))",
      "    (if (ref.test (ref $Str) (local.get $a))",
      "      (then (return (call $bytesEqual (local.get $a) (local.get $b)))))",
      -- Two floats are equal as floats: 0.0 is -0.0, and a NaN is nothing.
      "    (if (ref.test (ref $Flt) (local.get $a))",
      "      (then (return (f64.eq (call $unboxFloat (local.get $a)) (call $unboxFloat (local.get $b))))))",
      "    (if (ref.test (ref $I64) (local.get $a))",
      "      (then (return (i64.eq (call $unboxInt64 (local.get $a)) (call $unboxInt64 (local.get $b))))))",
      -- Two arrays of different lengths differ. Two of one length are
      -- compared by position.
      "    (if (ref.test (ref $Array) (local.get $a))",
      "      (then",
      "        (local.set $xa (ref.cast (ref $Array) (local.get $a)))",
      "        (local.set $xb (ref.cast (ref $Array) (local.get $b)))",
      "        (if (i32.ne (struct.get $Array $len (local.get $xa)) (struct.get $Array $len (local.get $xb)))",
      "          (then (return (i32.const 0))))",
      "        (block $done (loop $values",
      "          (br_if $done (i32.ge_u (local.get $i) (struct.get $Array $len (local.get $xa))))",
      "          (if (i32.eqz (call $same",
      "                (array.get $Items (struct.get $Array $items (local.get $xa)) (local.get $i))",
      "                (array.get $Items (struct.get $Array $items (local.get $xb)) (local.get $i))))",
      "            (then (return (i32.const 0))))",
      "          (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "          (br $values)))",
      "        (return (i32.const 1))))",
      "    (if (ref.test (ref $Record) (local.get $a))",
      "      (then",
      "        (local.set $ra (ref.cast (ref $Record) (local.get $a)))",
      "        (local.set $rb (ref.cast (ref $Record) (local.get $b)))",
      -- The labels are the first element, and they are the same.
      "        (local.set $i (i32.const 1))",
      "        (block $done (loop $fields",
      "          (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $ra))))",
      "          (if (i32.eqz (call $same",
      "                (array.get $Record (local.get $ra) (local.get $i))",
      "                (array.get $Record (local.get $rb) (local.get $i))))",
      "            (then (return (i32.const 0))))",
      "          (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "          (br $fields)))",
      "        (return (i32.const 1))))",
      "    (if (ref.test (ref $Variant) (local.get $a))",
      "      (then",
      "        (local.set $va (ref.cast (ref $Variant) (local.get $a)))",
      "        (local.set $vb (ref.cast (ref $Variant) (local.get $b)))",
      -- Two tags are two i31s.
      "        (if (i32.eqz (ref.eq (array.get $Variant (local.get $va) (i32.const 0))",
      "                             (array.get $Variant (local.get $vb) (i32.const 0))))",
      "          (then (return (i32.const 0))))",
      "        (local.set $i (i32.const 1))",
      "        (block $done (loop $carried",
      "          (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $va))))",
      "          (if (i32.eqz (call $same",
      "                (array.get $Variant (local.get $va) (local.get $i))",
      "                (array.get $Variant (local.get $vb) (local.get $i))))",
      "            (then (return (i32.const 0))))",
      "          (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "          (br $carried)))",
      "        (return (i32.const 1))))",
      -- A scalar. An int has one form, so a boxed one only equals a boxed
      -- one, and two i31s are equal exactly when ref.eq says so.
      "    (if (ref.test (ref $Num) (local.get $a))",
      "      (then",
      "        (if (i32.eqz (ref.test (ref $Num) (local.get $b)))",
      "          (then (return (i32.const 0))))",
      "        (return (i32.eq",
      "          (struct.get $Num $v (ref.cast (ref $Num) (local.get $a)))",
      "          (struct.get $Num $v (ref.cast (ref $Num) (local.get $b)))))))",
      "    (ref.eq (local.get $a) (local.get $b)))",
      "",
      "  (func $apply (param $fn (ref eq)) (param $arg (ref eq))",
      "        (param $k (ref null $Frame)) (result (ref eq))",
      "    (local $c (ref $Closure))",
      -- The continuation of a handler that holds nothing.
      "    (if (ref.test (ref $Cont) (local.get $fn))",
      "      (then",
      "        (return_call $ret",
      "          (local.get $arg)",
      "          (call $relink (ref.cast (ref $Cont) (local.get $fn)) (local.get $k) (i32.const 0) (ref.null eq)))))",
      "    (local.set $c (ref.cast (ref $Closure) (local.get $fn)))",
      "    (return_call_ref $Code",
      "      (local.get $arg)",
      "      (local.get $fn)",
      "      (ref.null eq)",
      "      (struct.get $Closure $env (local.get $c))",
      "      (local.get $k)",
      "      (struct.get $Closure $code (local.get $c))))",
      "",
      -- A call of two arguments of a function nothing knows. A continuation
      -- of a handler that holds a value takes two: what to resume with, and
      -- the value to hold next.
      "  (func $apply2 (param $fn (ref eq)) (param $arg (ref eq)) (param $next (ref eq))",
      "        (param $k (ref null $Frame)) (result (ref eq))",
      "    (local $c (ref $Closure2))",
      "    (if (ref.test (ref $Cont) (local.get $fn))",
      "      (then",
      "        (return_call $ret",
      "          (local.get $arg)",
      "          (call $relink (ref.cast (ref $Cont) (local.get $fn)) (local.get $k)",
      "            (i32.const 1) (local.get $next)))))",
      "    (local.set $c (ref.cast (ref $Closure2) (local.get $fn)))",
      "    (return_call_ref $Code2",
      "      (local.get $arg)",
      "      (local.get $fn)",
      "      (ref.null eq)",
      "      (struct.get $Closure2 $env (local.get $c))",
      "      (local.get $k)",
      "      (local.get $next)",
      "      (struct.get $Closure2 $code (local.get $c))))",
      "",
      -- The nearest mark at or below @f@. A frame records it when it is
      -- pushed, and a mark is its own answer.
      "  (func $nearest (param $f (ref null $Frame)) (result (ref null $Mark))",
      "    (if (ref.is_null (local.get $f)) (then (return (ref.null $Mark))))",
      "    (if (i32.eq (struct.get $Frame $tag (ref.as_non_null (local.get $f))) (i32.const 1))",
      "      (then (return (ref.cast (ref $Mark) (local.get $f)))))",
      "    (struct.get $Frame $handler (ref.as_non_null (local.get $f))))",
      "",
      -- Put a captured continuation back on top of @tail@.
      --
      -- If @tail@ is what was under the mark when the continuation was
      -- caught, the frames already end in the right place, and they are
      -- shared. Nothing mutates a frame, so sharing is safe however many
      -- times the continuation is resumed. That is the common case: a clause
      -- that resumes as the last thing it does.
      --
      -- Otherwise the frames are copied onto @tail@. The copy is built from
      -- the bottom, so each new frame can record the nearest mark below it,
      -- and it is a loop, so a deep continuation does not need a deep stack.
      --
      -- With @$replace@ set the mark holds @$state@ in the copy, so nothing
      -- is shared: the old frames still hold the old value, and resuming
      -- them again starts from there.
      "  (func $relink (param $t (ref $Cont)) (param $tail (ref null $Frame))",
      "        (param $replace i32) (param $state (ref null eq))",
      "        (result (ref null $Frame))",
      "    (local $mark (ref $Mark)) (local $f (ref null $Frame))",
      "    (local $frames (ref $Frames)) (local $n i32) (local $i i32)",
      "    (local $out (ref null $Frame))",
      "    (local.set $mark (struct.get $Cont $mark (local.get $t)))",
      "    (if (i32.and (i32.eqz (local.get $replace))",
      "                 (ref.eq (local.get $tail) (struct.get $Frame $next (local.get $mark))))",
      "      (then (return (struct.get $Cont $head (local.get $t)))))",
      "    (local.set $f (struct.get $Cont $head (local.get $t)))",
      "    (block $counted (loop $count",
      "      (local.set $n (i32.add (local.get $n) (i32.const 1)))",
      "      (br_if $counted (ref.eq (local.get $f) (local.get $mark)))",
      "      (local.set $f (struct.get $Frame $next (ref.as_non_null (local.get $f))))",
      "      (br $count)))",
      "    (local.set $frames (array.new_default $Frames (local.get $n)))",
      "    (local.set $f (struct.get $Cont $head (local.get $t)))",
      "    (block $filled (loop $fill",
      "      (br_if $filled (i32.ge_u (local.get $i) (local.get $n)))",
      "      (array.set $Frames (local.get $frames) (local.get $i) (local.get $f))",
      "      (local.set $f (struct.get $Frame $next (ref.as_non_null (local.get $f))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $fill)))",
      "    (local.set $out (local.get $tail))",
      "    (block $built (loop $build",
      "      (br_if $built (i32.eqz (local.get $n)))",
      "      (local.set $n (i32.sub (local.get $n) (i32.const 1)))",
      -- The last frame counted is the mark itself, and it is copied first.
      "      (local.set $out (call $copy",
      "        (ref.as_non_null (array.get $Frames (local.get $frames) (local.get $n)))",
      "        (local.get $out)",
      "        (local.get $replace) (local.get $state)))",
      "      (local.set $replace (i32.const 0))",
      "      (br $build)))",
      "    (local.get $out))",
      "",
      "  (func $copy (param $f (ref $Frame)) (param $next (ref null $Frame))",
      "        (param $replace i32) (param $state (ref null eq))",
      "        (result (ref null $Frame))",
      "    (local $r (ref $Return))",
      "    (local $m (ref $Mark))",
      "    (if (i32.eqz (struct.get $Frame $tag (local.get $f)))",
      "      (then",
      "        (local.set $r (ref.cast (ref $Return) (local.get $f)))",
      "        (return (struct.new $Return (i32.const 0) (local.get $next)",
      "          (call $nearest (local.get $next))",
      "          (struct.get $Return $code (local.get $r))",
      "          (struct.get $Return $env (local.get $r))))))",
      "    (local.set $m (ref.cast (ref $Mark) (local.get $f)))",
      "    (struct.new $Mark (i32.const 1) (local.get $next)",
      "      (call $nearest (local.get $next))",
      "      (struct.get $Mark $effect (local.get $m))",
      "      (struct.get $Mark $rcode (local.get $m))",
      "      (struct.get $Mark $renv (local.get $m))",
      "      (struct.get $Mark $clauses (local.get $m))",
      "      (if (result (ref null eq)) (local.get $replace)",
      "        (then (local.get $state))",
      "        (else (struct.get $Mark $state (local.get $m))))",
      "      (i32.const 0)))",
      "",
      -- Capture the frames from @$k@ down to @$m@. Every mark among them may
      -- now be seen again by a resume, so none of them may change in place.
      "  (func $capture (param $k (ref null $Frame)) (param $m (ref $Mark))",
      "        (result (ref $Cont))",
      "    (local $at (ref null $Mark))",
      "    (local.set $at (call $nearest (local.get $k)))",
      "    (block $done (loop $mark",
      "      (br_if $done (ref.is_null (local.get $at)))",
      "      (struct.set $Mark $shared (ref.as_non_null (local.get $at)) (i32.const 1))",
      "      (br_if $done (ref.eq (local.get $at) (local.get $m)))",
      "      (local.set $at (struct.get $Frame $handler (ref.as_non_null (local.get $at))))",
      "      (br $mark)))",
      "    (struct.new $Cont (local.get $k) (local.get $m)))",
      "",
      -- The end of a clause run in place, of a handler that holds a value.
      -- Its handler is the first one for the effect on the way out, and it
      -- holds @$next@ from here on. When nothing captured holds that mark it
      -- is written; otherwise the frames down to it are copied, the copy
      -- holds @$next@, and the old frames still hold what they did.
      "  (func $hold (param $effect i32) (param $v (ref eq)) (param $next (ref eq))",
      "        (param $k (ref null $Frame)) (result (ref eq))",
      "    (local $m (ref $Mark))",
      "    (local.set $m (ref.as_non_null (call $nearest (local.get $k))))",
      "    (block $found (loop $walk",
      "      (br_if $found (i32.eq (struct.get $Mark $effect (local.get $m)) (local.get $effect)))",
      "      (local.set $m (ref.as_non_null (struct.get $Frame $handler (local.get $m))))",
      "      (br $walk)))",
      "    (if (i32.eqz (struct.get $Mark $shared (local.get $m)))",
      "      (then",
      "        (struct.set $Mark $state (local.get $m) (local.get $next))",
      "        (return_call $ret (local.get $v) (local.get $k))))",
      "    (return_call $ret (local.get $v)",
      "      (call $relink (struct.new $Cont (local.get $k) (local.get $m))",
      "        (struct.get $Frame $next (local.get $m)) (i32.const 1) (local.get $next))))",
      "",
      -- Find the innermost mark for the effect that has a clause for the
      -- operation. The walk goes from mark to mark. The captured part keeps
      -- the mark, so a resume reinstalls the handler. These are deep
      -- handlers, as phase 0 settled.
      "  (func $perform (param $effect i32) (param $op i32) (param $arg (ref eq))",
      "        (param $k (ref null $Frame)) (result (ref eq))",
      "    (local $m (ref null $Mark))",
      "    (local $cs (ref $Clauses))",
      "    (local $c (ref $Clause))",
      "    (local $i i32)",
      "    (local.set $m (call $nearest (local.get $k)))",
      "    (block $none",
      "      (loop $walk",
      "        (br_if $none (ref.is_null (local.get $m)))",
      "        (if (i32.eq (struct.get $Mark $effect (ref.as_non_null (local.get $m))) (local.get $effect))",
      "          (then",
      "            (local.set $cs (struct.get $Mark $clauses (ref.as_non_null (local.get $m))))",
      "            (local.set $i (i32.const 0))",
      "            (block $noclause",
      "              (loop $find",
      "                (br_if $noclause",
      "                  (i32.ge_u (local.get $i) (array.len (local.get $cs))))",
      "                (local.set $c (array.get $Clauses (local.get $cs) (local.get $i)))",
      "                (if (i32.eq (struct.get $Clause $op (local.get $c)) (local.get $op))",
      "                  (then",
      -- In place: no capture, and the clause answers to all of @$k@.
      "                    (if (i32.eq (struct.get $Clause $inplace (local.get $c)) (i32.const 1))",
      "                      (then",
      "                        (return_call_ref $Code",
      "                          (local.get $arg)",
      "                          (struct.get $Mark $state (ref.as_non_null (local.get $m)))",
      "                          (ref.null eq)",
      "                          (struct.get $Clause $env (local.get $c))",
      "                          (local.get $k)",
      "                          (struct.get $Clause $code (local.get $c)))))",
      -- A clause that never resumes needs no continuation. Nothing can
      -- resume it, so no mark has to be marked shared either.
      "                    (return_call_ref $Code",
      "                      (local.get $arg)",
      "                      (struct.get $Mark $state (ref.as_non_null (local.get $m)))",
      "                      (if (result (ref null eq)) (i32.eq (struct.get $Clause $inplace (local.get $c)) (i32.const 2))",
      "                        (then (ref.null eq))",
      "                        (else (call $capture (local.get $k) (ref.as_non_null (local.get $m)))))",
      "                      (struct.get $Clause $env (local.get $c))",
      "                      (struct.get $Frame $next (ref.as_non_null (local.get $m)))",
      "                      (struct.get $Clause $code (local.get $c)))))",
      "                (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "                (br $find)))))",
      "        (local.set $m (struct.get $Frame $handler (ref.as_non_null (local.get $m))))",
      "        (br $walk)))",
      -- Nothing in the program handles it, so it goes outside the program:
      -- an import, or a return to the host. See '$outside' in
      -- "Compiler.Wasm.Emit". An import returns once, which makes a host
      -- effect one-shot.
      "    (return_call $outside (local.get $op) (local.get $arg) (local.get $k)))"
    ]
