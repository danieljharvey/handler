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
-- @$Code@ is one signature for every block, so any block can
-- @return_call_ref@ any other. The four registers are its parameters, and
-- only the block that finds a null continuation returns.
types :: String
types =
  unlines
    [ "  (rec",
      "    (type $Value (sub (struct)))",
      "    (type $Num (sub $Value (struct (field $v i32))))",
      -- A string is a GC array of bytes. Nothing about it lives in linear
      -- memory, which is what makes the boundary cost real: getting one out
      -- to a host means copying it byte by byte.
      "    (type $Bytes (array (mut i8)))",
      -- A string is a view of bytes: where it starts in them, how many it
      -- has, and whether every one is ASCII. Nothing writes to the bytes
      -- once they are made, so take and drop share them and copy nothing.
      -- In an ASCII string a character is a byte, so length, take and drop
      -- need no scan for where characters start.
      "    (type $Str (sub $Value (struct (field $bytes (ref $Bytes)) (field $start i32)",
      "                                   (field $len i32) (field $ascii i32))))",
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
      -- An array is what it holds, in order, and nothing else. Its slots
      -- are mutable only because array.copy writes into a new one. Nothing
      -- writes to an array after the instruction that makes it.
      "    (type $Array (array (mut (ref eq))))",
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
      -- A captured continuation is the frames from the head down to the mark
      -- that caught it, the mark included. The search has to find that mark
      -- anyway, and nothing has to count the frames on the way.
      "    (type $Cont (sub $Value (struct (field $head (ref null $Frame))",
      "                                    (field $mark (ref $Mark)))))",
      -- The continuation of a handler that holds a value, given what to
      -- resume with and waiting for the value to hold next.
      "    (type $Resume (sub $Value (struct (field $cont (ref $Cont))",
      "                                      (field $value (ref eq)))))",
      -- A clause that runs in place answers to the perform's continuation
      -- and is given no captured one. See "Compiler.Core.Resume".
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
  unlines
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
      "  (func $charLength (param $s (ref eq)) (result i32)",
      "    (local $str (ref $Str)) (local $b (ref $Bytes)) (local $i i32) (local $end i32) (local $n i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (if (struct.get $Str $ascii (local.get $str))",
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
      "  (func $charOffset (param $str (ref $Str)) (param $n i32) (result i32)",
      "    (local $b (ref $Bytes)) (local $i i32) (local $end i32) (local $seen i32) (local $from i32)",
      "    (if (i32.lt_s (local.get $n) (i32.const 0))",
      "      (then (return (i32.const 0))))",
      "    (if (struct.get $Str $ascii (local.get $str))",
      "      (then (return (select (local.get $n) (struct.get $Str $len (local.get $str))",
      "        (i32.lt_s (local.get $n) (struct.get $Str $len (local.get $str)))))))",
      "    (local.set $b (struct.get $Str $bytes (local.get $str)))",
      "    (local.set $from (struct.get $Str $start (local.get $str)))",
      "    (local.set $i (local.get $from))",
      "    (local.set $end (i32.add (local.get $from) (struct.get $Str $len (local.get $str))))",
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
      "      (struct.get $Str $ascii (local.get $str))))",
      "",
      "  (func $dropChars (param $s (ref eq)) (param $n i32)",
      "        (result (ref eq))",
      "    (local $str (ref $Str)) (local $off i32)",
      "    (local.set $str (ref.cast (ref $Str) (local.get $s)))",
      "    (local.set $off (call $charOffset (local.get $str) (local.get $n)))",
      "    (struct.new $Str (struct.get $Str $bytes (local.get $str))",
      "      (i32.add (struct.get $Str $start (local.get $str)) (local.get $off))",
      "      (i32.sub (struct.get $Str $len (local.get $str)) (local.get $off))",
      "      (struct.get $Str $ascii (local.get $str))))",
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
      "      (i32.lt_u (local.get $high) (i32.const 128))))",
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
      "  (func $concat (param $a (ref eq)) (param $b (ref eq))",
      "        (result (ref eq))",
      "    (local $x (ref $Str)) (local $y (ref $Str)) (local $out (ref $Bytes))",
      "    (local.set $x (ref.cast (ref $Str) (local.get $a)))",
      "    (local.set $y (ref.cast (ref $Str) (local.get $b)))",
      "    (if (i32.eqz (struct.get $Str $len (local.get $x))) (then (return (local.get $y))))",
      "    (if (i32.eqz (struct.get $Str $len (local.get $y))) (then (return (local.get $x))))",
      "    (local.set $out (array.new_default $Bytes",
      "      (i32.add (struct.get $Str $len (local.get $x)) (struct.get $Str $len (local.get $y)))))",
      "    (array.copy $Bytes $Bytes (local.get $out) (i32.const 0)",
      "      (struct.get $Str $bytes (local.get $x)) (struct.get $Str $start (local.get $x))",
      "      (struct.get $Str $len (local.get $x)))",
      "    (array.copy $Bytes $Bytes (local.get $out) (struct.get $Str $len (local.get $x))",
      "      (struct.get $Str $bytes (local.get $y)) (struct.get $Str $start (local.get $y))",
      "      (struct.get $Str $len (local.get $y)))",
      "    (struct.new $Str (local.get $out) (i32.const 0) (array.len (local.get $out))",
      "      (i32.and (struct.get $Str $ascii (local.get $x)) (struct.get $Str $ascii (local.get $y)))))",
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
      -- @get@. Some of the value at the index, or None. The tags are the
      -- program's numbers for the two cases.
      "  (func $arrayGet (param $xs (ref eq)) (param $i i32) (param $some i32) (param $none i32)",
      "        (result (ref eq))",
      "    (local $a (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      -- One unsigned test covers both ends: a negative index is a big one.
      "    (if (i32.ge_u (local.get $i) (array.len (local.get $a)))",
      "      (then (return (array.new_fixed $Variant 2 (ref.i31 (local.get $none)) (ref.i31 (i32.const 0))))))",
      "    (array.new_fixed $Variant 2 (ref.i31 (local.get $some))",
      "      (array.get $Array (local.get $a) (local.get $i))))",
      "",
      -- @set@. A copy with one value changed, or the array itself when the
      -- index is not in it. Nothing changes an array, so that is safe.
      "  (func $arraySet (param $xs (ref eq)) (param $i i32) (param $v (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $out (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (if (i32.ge_u (local.get $i) (array.len (local.get $a)))",
      "      (then (return (local.get $a))))",
      "    (local.set $out (array.new $Array (local.get $v) (array.len (local.get $a))))",
      "    (array.copy $Array $Array (local.get $out) (i32.const 0)",
      "      (local.get $a) (i32.const 0) (local.get $i))",
      "    (array.copy $Array $Array (local.get $out) (i32.add (local.get $i) (i32.const 1))",
      "      (local.get $a) (i32.add (local.get $i) (i32.const 1))",
      "      (i32.sub (array.len (local.get $a)) (i32.add (local.get $i) (i32.const 1))))",
      "    (local.get $out))",
      "",
      -- @push@. A copy one longer, with the value at the end.
      "  (func $arrayPush (param $xs (ref eq)) (param $v (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $out (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $out (array.new $Array (local.get $v)",
      "      (i32.add (array.len (local.get $a)) (i32.const 1))))",
      "    (array.copy $Array $Array (local.get $out) (i32.const 0)",
      "      (local.get $a) (i32.const 0) (array.len (local.get $a)))",
      "    (local.get $out))",
      "",
      -- @slice@. Each end is clamped to the array first, so the copy is
      -- never out of bounds.
      "  (func $arraySlice (param $xs (ref eq)) (param $from i32) (param $to i32)",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $out (ref $Array)) (local $n i32)",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $from (call $clamp (local.get $from) (array.len (local.get $a))))",
      "    (local.set $to (call $clamp (local.get $to) (array.len (local.get $a))))",
      "    (local.set $n (select (i32.sub (local.get $to) (local.get $from)) (i32.const 0)",
      "      (i32.gt_s (local.get $to) (local.get $from))))",
      "    (local.set $out (array.new_fixed $Array 0))",
      "    (if (i32.eqz (local.get $n)) (then (return (local.get $out))))",
      "    (local.set $out (array.new $Array",
      "      (array.get $Array (local.get $a) (local.get $from)) (local.get $n)))",
      "    (array.copy $Array $Array (local.get $out) (i32.const 0)",
      "      (local.get $a) (local.get $from) (local.get $n))",
      "    (local.get $out))",
      "",
      "  (func $clamp (param $i i32) (param $length i32) (result i32)",
      "    (if (i32.lt_s (local.get $i) (i32.const 0)) (then (return (i32.const 0))))",
      "    (if (i32.gt_s (local.get $i) (local.get $length)) (then (return (local.get $length))))",
      "    (local.get $i))",
      "",
      -- @append@. A fresh array, then both halves copied into it.
      "  (func $arrayAppend (param $xs (ref eq)) (param $ys (ref eq))",
      "        (result (ref eq))",
      "    (local $a (ref $Array)) (local $b (ref $Array)) (local $out (ref $Array))",
      "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
      "    (local.set $b (ref.cast (ref $Array) (local.get $ys)))",
      "    (if (i32.eqz (array.len (local.get $a))) (then (return (local.get $b))))",
      "    (if (i32.eqz (array.len (local.get $b))) (then (return (local.get $a))))",
      "    (local.set $out (array.new $Array (array.get $Array (local.get $a) (i32.const 0))",
      "      (i32.add (array.len (local.get $a)) (array.len (local.get $b)))))",
      "    (array.copy $Array $Array (local.get $out) (array.len (local.get $a))",
      "      (local.get $b) (i32.const 0) (array.len (local.get $b)))",
      "    (array.copy $Array $Array (local.get $out) (i32.const 0)",
      "      (local.get $a) (i32.const 0) (array.len (local.get $a)))",
      "    (local.get $out))",
      "",
      -- @repeat@. None at all for a count below one.
      "  (func $arrayRepeat (param $n i32) (param $v (ref eq)) (result (ref eq))",
      "    (array.new $Array (local.get $v)",
      "      (select (local.get $n) (i32.const 0) (i32.gt_s (local.get $n) (i32.const 0)))))",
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
      "    (if (ref.test (ref $Str) (local.get $a))",
      "      (then (return (call $bytesEqual (local.get $a) (local.get $b)))))",
      -- Two arrays of different lengths differ. Two of one length are
      -- compared by position.
      "    (if (ref.test (ref $Array) (local.get $a))",
      "      (then",
      "        (local.set $xa (ref.cast (ref $Array) (local.get $a)))",
      "        (local.set $xb (ref.cast (ref $Array) (local.get $b)))",
      "        (if (i32.ne (array.len (local.get $xa)) (array.len (local.get $xb)))",
      "          (then (return (i32.const 0))))",
      "        (block $done (loop $values",
      "          (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $xa))))",
      "          (if (i32.eqz (call $same",
      "                (array.get $Array (local.get $xa) (local.get $i))",
      "                (array.get $Array (local.get $xb) (local.get $i))))",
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
      "    (local $t (ref $Cont))",
      "    (local $resume (ref $Resume))",
      "    (if (ref.test (ref $Cont) (local.get $fn))",
      "      (then",
      "        (local.set $t (ref.cast (ref $Cont) (local.get $fn)))",
      -- A handler that holds a value resumes with the next one too, so the
      -- first argument waits for the second.
      "        (if (i32.eqz (ref.is_null (struct.get $Mark $state (struct.get $Cont $mark (local.get $t)))))",
      "          (then (return_call $ret (struct.new $Resume (local.get $t) (local.get $arg)) (local.get $k))))",
      "        (return_call $ret",
      "          (local.get $arg)",
      "          (call $relink (local.get $t) (local.get $k) (i32.const 0) (ref.null eq)))))",
      "    (if (ref.test (ref $Resume) (local.get $fn))",
      "      (then",
      "        (local.set $resume (ref.cast (ref $Resume) (local.get $fn)))",
      "        (return_call $ret",
      "          (struct.get $Resume $value (local.get $resume))",
      "          (call $relink (struct.get $Resume $cont (local.get $resume)) (local.get $k)",
      "            (i32.const 1) (local.get $arg)))))",
      "    (local.set $c (ref.cast (ref $Closure) (local.get $fn)))",
      "    (return_call_ref $Code",
      "      (local.get $arg)",
      "      (local.get $fn)",
      "      (ref.null eq)",
      "      (struct.get $Closure $env (local.get $c))",
      "      (local.get $k)",
      "      (struct.get $Closure $code (local.get $c))))",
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
      "                    (if (struct.get $Clause $inplace (local.get $c))",
      "                      (then",
      "                        (return_call_ref $Code",
      "                          (local.get $arg)",
      "                          (struct.get $Mark $state (ref.as_non_null (local.get $m)))",
      "                          (ref.null eq)",
      "                          (struct.get $Clause $env (local.get $c))",
      "                          (local.get $k)",
      "                          (struct.get $Clause $code (local.get $c)))))",
      "                    (return_call_ref $Code",
      "                      (local.get $arg)",
      "                      (struct.get $Mark $state (ref.as_non_null (local.get $m)))",
      "                      (call $capture (local.get $k) (ref.as_non_null (local.get $m)))",
      "                      (struct.get $Clause $env (local.get $c))",
      "                      (struct.get $Frame $next (ref.as_non_null (local.get $m)))",
      "                      (struct.get $Clause $code (local.get $c)))))",
      "                (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "                (br $find)))))",
      "        (local.set $m (struct.get $Frame $handler (ref.as_non_null (local.get $m))))",
      "        (br $walk)))",
      -- Nothing in the program handles it, so it is an import. An import
      -- returns once, which makes a host effect one-shot.
      "    (return_call $ret (call $host (local.get $op) (local.get $arg)) (local.get $k)))"
    ]
