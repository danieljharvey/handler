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
-- @$Num@ boxes every scalar. The typechecker already proved which of int,
-- bool and unit a value is, so nothing needs a runtime tag: false is 0 and
-- unit is 0.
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
      "    (type $Str (sub $Value (struct (field $bytes (ref $Bytes)))))",
      -- A record carries its labels, as small integers, beside its values.
      -- Nothing downstream of the typechecker knows a record's shape, so a
      -- field is found by looking, not by an offset. Type-directed
      -- compilation would turn that scan into one index.
      -- A variant is which case it is, and what that case carries. The tag is
      -- the same small integer a record uses for a field name.
      "    (type $Variant (sub $Value (struct (field $tag i32)",
      "                                       (field $payload (ref $Value)))))",
      "    (type $Labels (array i32))",
      "    (type $Record (sub $Value (struct (field $labels (ref $Labels))",
      "                                      (field $values (ref $Env)))))",
      "    (type $Env (array (ref $Value)))",
      "    (type $Code (func (param (ref $Value))         ;; param",
      "                      (param (ref null $Value))    ;; self",
      "                      (param (ref null $Value))    ;; cont",
      "                      (param (ref $Env))           ;; env",
      "                      (param (ref null $Frame))    ;; k",
      "                      (result (ref $Value))))",
      "    (type $Closure (sub $Value (struct (field $code (ref $Code))",
      "                                       (field $env (ref $Env)))))",
      -- A captured continuation is the head of the frame list plus how many
      -- frames belong to it. Counting beats a boundary pointer, because the
      -- count is worked out during the search anyway.
      "    (type $Cont (sub $Value (struct (field $head (ref null $Frame))",
      "                                    (field $depth i32))))",
      "    (type $Clause (struct (field $op i32)",
      "                          (field $code (ref $Code))",
      "                          (field $env (ref $Env))))",
      "    (type $Clauses (array (ref $Clause)))",
      "    (type $Frame (sub (struct (field $tag i32)",
      "                              (field $next (ref null $Frame)))))",
      "    (type $Return (sub $Frame (struct (field $tag i32)",
      "                                      (field $next (ref null $Frame))",
      "                                      (field $code (ref $Code))",
      "                                      (field $env (ref $Env)))))",
      "    (type $Mark (sub $Frame (struct (field $tag i32)",
      "                                    (field $next (ref null $Frame))",
      "                                    (field $effect i32)",
      "                                    (field $rcode (ref $Code))",
      "                                    (field $renv (ref $Env))",
      "                                    (field $clauses (ref $Clauses))))))"
    ]

-- | The steps that are not per-block.
--
-- Tag 0 is a return frame and tag 1 is a handler mark. Every jump between
-- blocks is a @return_call@, so the native stack never grows.
helpers :: String
helpers =
  unlines
    [ -- Hand a value to the continuation. An empty one ends the program; a
      -- return frame runs its block; a mark pops and runs the return clause.
      "  (func $ret (param $v (ref $Value)) (param $k (ref null $Frame))",
      "        (result (ref $Value))",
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
      "          (ref.null $Value)",
      "          (ref.null $Value)",
      "          (struct.get $Return $env (local.get $r))",
      "          (struct.get $Frame $next (local.get $f))",
      "          (struct.get $Return $code (local.get $r)))))",
      "    (local.set $m (ref.cast (ref $Mark) (local.get $f)))",
      "    (return_call_ref $Code",
      "      (local.get $v)",
      "      (ref.null $Value)",
      "      (ref.null $Value)",
      "      (struct.get $Mark $renv (local.get $m))",
      "      (struct.get $Frame $next (local.get $f))",
      "      (struct.get $Mark $rcode (local.get $m))))",
      "",
      -- Apply a function value. A closure enters its block; a captured
      -- continuation is put back on top of the current one.
      -- The cost of a boundary, in full. A string lives in the GC heap, and
      -- fd_write reads linear memory, so every byte is copied across by hand.
      -- There is no instruction that does it.
      "  (func $copyToMemory (param $s (ref $Value)) (param $at i32) (result i32)",
      "    (local $b (ref $Bytes)) (local $i i32) (local $n i32)",
      "    (local.set $b (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $s))))",
      "    (local.set $n (array.len (local.get $b)))",
      "    (block $done (loop $byte",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $n)))",
      "      (i32.store8 (i32.add (local.get $at) (local.get $i))",
      "        (array.get_u $Bytes (local.get $b) (local.get $i)))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $byte)))",
      "    (local.get $n))",
      "",
      "  (func $byteLength (param $s (ref $Value)) (result i32)",
      "    (array.len (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $s)))))",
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
      -- @length@, @take@ and @drop@ count characters, not bytes. A byte is
      -- a UTF-8 continuation byte when its top two bits are 10, and every
      -- other byte starts one character. Counting bytes instead would let
      -- @take@ cut a character in half, and half a character is not a
      -- string a component may hand across the boundary.
      "  (func $charLength (param $s (ref $Value)) (result i32)",
      "    (local $b (ref $Bytes)) (local $i i32) (local $n i32)",
      "    (local.set $b (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $s))))",
      "    (block $done (loop $scan",
      "      (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $b))))",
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
      "  (func $charOffset (param $b (ref $Bytes)) (param $n i32) (result i32)",
      "    (local $i i32) (local $seen i32)",
      "    (if (i32.lt_s (local.get $n) (i32.const 0))",
      "      (then (return (i32.const 0))))",
      "    (block $done (loop $character",
      "      (br_if $done (i32.ge_s (local.get $seen) (local.get $n)))",
      "      (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $b))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (block $stepped (loop $continuation",
      "        (br_if $stepped (i32.ge_u (local.get $i) (array.len (local.get $b))))",
      "        (br_if $stepped (i32.ne",
      "          (i32.and (array.get_u $Bytes (local.get $b) (local.get $i))",
      "            (i32.const 192))",
      "          (i32.const 128)))",
      "        (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "        (br $continuation)))",
      "      (local.set $seen (i32.add (local.get $seen) (i32.const 1)))",
      "      (br $character)))",
      "    (local.get $i))",
      "",
      -- The bytes from @$from@ up to @$to@, as a new string.
      "  (func $slice (param $b (ref $Bytes)) (param $from i32) (param $to i32)",
      "        (result (ref $Value))",
      "    (local $out (ref $Bytes))",
      "    (local.set $out",
      "      (array.new_default $Bytes (i32.sub (local.get $to) (local.get $from))))",
      "    (array.copy $Bytes $Bytes (local.get $out) (i32.const 0)",
      "      (local.get $b) (local.get $from)",
      "      (i32.sub (local.get $to) (local.get $from)))",
      "    (struct.new $Str (local.get $out)))",
      "",
      "  (func $takeChars (param $s (ref $Value)) (param $n i32)",
      "        (result (ref $Value))",
      "    (local $b (ref $Bytes))",
      "    (local.set $b (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $s))))",
      "    (call $slice (local.get $b) (i32.const 0)",
      "      (call $charOffset (local.get $b) (local.get $n))))",
      "",
      "  (func $dropChars (param $s (ref $Value)) (param $n i32)",
      "        (result (ref $Value))",
      "    (local $b (ref $Bytes))",
      "    (local.set $b (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $s))))",
      "    (call $slice (local.get $b)",
      "      (call $charOffset (local.get $b) (local.get $n))",
      "      (array.len (local.get $b))))",
      "",
      -- Read a string back out of linear memory. The other half of
      -- @$copyToMemory@: a host answers in bytes, and a value has to be a GC
      -- array before anything here can hold it.
      "  (func $fromMemory (param $at i32) (param $len i32) (result (ref $Value))",
      "    (local $b (ref $Bytes)) (local $i i32)",
      "    (local.set $b (array.new_default $Bytes (local.get $len)))",
      "    (block $done (loop $byte",
      "      (br_if $done (i32.ge_u (local.get $i) (local.get $len)))",
      "      (array.set $Bytes (local.get $b) (local.get $i)",
      "        (i32.load8_u (i32.add (local.get $at) (local.get $i))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $byte)))",
      "    (struct.new $Str (local.get $b)))",
      "",
      -- Find one field. The label list is short, so a scan is honest.
      "  (func $field (param $r (ref $Value)) (param $label i32)",
      "        (result (ref $Value))",
      "    (local $rec (ref $Record)) (local $labels (ref $Labels)) (local $i i32)",
      "    (local.set $rec (ref.cast (ref $Record) (local.get $r)))",
      "    (local.set $labels (struct.get $Record $labels (local.get $rec)))",
      "    (block $missing (loop $look",
      "      (br_if $missing (i32.ge_u (local.get $i) (array.len (local.get $labels))))",
      "      (if (i32.eq (array.get $Labels (local.get $labels) (local.get $i))",
      "                  (local.get $label))",
      "        (then (return (array.get $Env",
      "          (struct.get $Record $values (local.get $rec)) (local.get $i)))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $look)))",
      "    (unreachable))",
      "",
      -- @++@. A fresh array, then both halves copied into it.
      "  (func $concat (param $a (ref $Value)) (param $b (ref $Value))",
      "        (result (ref $Value))",
      "    (local $x (ref $Bytes)) (local $y (ref $Bytes)) (local $out (ref $Bytes))",
      "    (local.set $x (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $a))))",
      "    (local.set $y (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $b))))",
      "    (local.set $out (array.new_default $Bytes",
      "      (i32.add (array.len (local.get $x)) (array.len (local.get $y)))))",
      "    (array.copy $Bytes $Bytes (local.get $out) (i32.const 0)",
      "      (local.get $x) (i32.const 0) (array.len (local.get $x)))",
      "    (array.copy $Bytes $Bytes (local.get $out) (array.len (local.get $x))",
      "      (local.get $y) (i32.const 0) (array.len (local.get $y)))",
      "    (struct.new $Str (local.get $out)))",
      "",
      -- @==@ on two strings. The length first, then the bytes.
      "  (func $bytesEqual (param $a (ref $Value)) (param $b (ref $Value))",
      "        (result i32)",
      "    (local $x (ref $Bytes)) (local $y (ref $Bytes)) (local $i i32)",
      "    (local.set $x (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $a))))",
      "    (local.set $y (struct.get $Str $bytes (ref.cast (ref $Str) (local.get $b))))",
      "    (if (i32.ne (array.len (local.get $x)) (array.len (local.get $y)))",
      "      (then (return (i32.const 0))))",
      "    (block $same (loop $next",
      "      (br_if $same (i32.ge_u (local.get $i) (array.len (local.get $x))))",
      "      (if (i32.ne (array.get_u $Bytes (local.get $x) (local.get $i))",
      "                  (array.get_u $Bytes (local.get $y) (local.get $i)))",
      "        (then (return (i32.const 0))))",
      "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "      (br $next)))",
      "    (i32.const 1))",
      "",
      -- @==@. The typechecker proved both sides are one scalar type, so the
      -- shape of the left one says which comparison this is. Every scalar
      -- other than a string is one @i32@ in a @$Num@.
      "  (func $equal (param $a (ref $Value)) (param $b (ref $Value))",
      "        (result (ref $Value))",
      "    (struct.new $Num (call $same (local.get $a) (local.get $b))))",
      "",
      -- @==@ walks the value, because nothing after the typechecker knows a
      -- type. It has already said the two sides are one type, so a record
      -- meets a record and a variant meets a variant, and two records of one
      -- type carry their fields in the same order. So the fields are compared
      -- by position and the labels need no second scan.
      "  (func $same (param $a (ref $Value)) (param $b (ref $Value)) (result i32)",
      "    (local $ra (ref $Record)) (local $rb (ref $Record)) (local $i i32)",
      "    (local $va (ref $Variant)) (local $vb (ref $Variant))",
      "    (if (ref.test (ref $Str) (local.get $a))",
      "      (then (return (call $bytesEqual (local.get $a) (local.get $b)))))",
      "    (if (ref.test (ref $Record) (local.get $a))",
      "      (then",
      "        (local.set $ra (ref.cast (ref $Record) (local.get $a)))",
      "        (local.set $rb (ref.cast (ref $Record) (local.get $b)))",
      "        (block $done (loop $fields",
      "          (br_if $done (i32.ge_u (local.get $i)",
      "            (array.len (struct.get $Record $values (local.get $ra)))))",
      "          (if (i32.eqz (call $same",
      "                (array.get $Env",
      "                  (struct.get $Record $values (local.get $ra)) (local.get $i))",
      "                (array.get $Env",
      "                  (struct.get $Record $values (local.get $rb)) (local.get $i))))",
      "            (then (return (i32.const 0))))",
      "          (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "          (br $fields)))",
      "        (return (i32.const 1))))",
      "    (if (ref.test (ref $Variant) (local.get $a))",
      "      (then",
      "        (local.set $va (ref.cast (ref $Variant) (local.get $a)))",
      "        (local.set $vb (ref.cast (ref $Variant) (local.get $b)))",
      "        (if (i32.ne (struct.get $Variant $tag (local.get $va))",
      "                    (struct.get $Variant $tag (local.get $vb)))",
      "          (then (return (i32.const 0))))",
      "        (return (call $same",
      "          (struct.get $Variant $payload (local.get $va))",
      "          (struct.get $Variant $payload (local.get $vb))))))",
      "    (i32.eq",
      "      (struct.get $Num $v (ref.cast (ref $Num) (local.get $a)))",
      "      (struct.get $Num $v (ref.cast (ref $Num) (local.get $b)))))",
      "",
      "  (func $apply (param $fn (ref $Value)) (param $arg (ref $Value))",
      "        (param $k (ref null $Frame)) (result (ref $Value))",
      "    (local $c (ref $Closure))",
      "    (local $t (ref $Cont))",
      "    (if (ref.test (ref $Cont) (local.get $fn))",
      "      (then",
      "        (local.set $t (ref.cast (ref $Cont) (local.get $fn)))",
      "        (return_call $ret",
      "          (local.get $arg)",
      "          (call $relink",
      "            (struct.get $Cont $head (local.get $t))",
      "            (struct.get $Cont $depth (local.get $t))",
      "            (local.get $k)))))",
      "    (local.set $c (ref.cast (ref $Closure) (local.get $fn)))",
      "    (return_call_ref $Code",
      "      (local.get $arg)",
      "      (local.get $fn)",
      "      (ref.null $Value)",
      "      (struct.get $Closure $env (local.get $c))",
      "      (local.get $k)",
      "      (struct.get $Closure $code (local.get $c))))",
      "",
      -- Copy the first @depth@ frames of @head@ and hang the copy on @tail@.
      -- Nothing is mutated in place, so a captured continuation stays good
      -- however many times it is resumed.
      "  (func $relink (param $head (ref null $Frame)) (param $depth i32)",
      "        (param $tail (ref null $Frame)) (result (ref null $Frame))",
      "    (local $i i32)",
      "    (local $f (ref $Frame))",
      "    (local $out (ref null $Frame))",
      "    (if (i32.eqz (local.get $depth)) (then (return (local.get $tail))))",
      "    (local.set $f (ref.as_non_null (local.get $head)))",
      "    (local.set $out",
      "      (call $relink",
      "        (struct.get $Frame $next (local.get $f))",
      "        (i32.sub (local.get $depth) (i32.const 1))",
      "        (local.get $tail)))",
      "    (return_call $copy (local.get $f) (local.get $out)))",
      "",
      "  (func $copy (param $f (ref $Frame)) (param $next (ref null $Frame))",
      "        (result (ref null $Frame))",
      "    (local $r (ref $Return))",
      "    (local $m (ref $Mark))",
      "    (if (i32.eqz (struct.get $Frame $tag (local.get $f)))",
      "      (then",
      "        (local.set $r (ref.cast (ref $Return) (local.get $f)))",
      "        (return (struct.new $Return (i32.const 0) (local.get $next)",
      "          (struct.get $Return $code (local.get $r))",
      "          (struct.get $Return $env (local.get $r))))))",
      "    (local.set $m (ref.cast (ref $Mark) (local.get $f)))",
      "    (struct.new $Mark (i32.const 1) (local.get $next)",
      "      (struct.get $Mark $effect (local.get $m))",
      "      (struct.get $Mark $rcode (local.get $m))",
      "      (struct.get $Mark $renv (local.get $m))",
      "      (struct.get $Mark $clauses (local.get $m))))",
      "",
      -- Find the innermost mark for the effect that has a clause for the
      -- operation. The captured part keeps the mark, so a resume reinstalls
      -- the handler. These are deep handlers, as phase 0 settled.
      "  (func $perform (param $effect i32) (param $op i32) (param $arg (ref $Value))",
      "        (param $k (ref null $Frame)) (result (ref $Value))",
      "    (local $f (ref null $Frame))",
      "    (local $m (ref $Mark))",
      "    (local $cs (ref $Clauses))",
      "    (local $c (ref $Clause))",
      "    (local $depth i32)",
      "    (local $i i32)",
      "    (local.set $f (local.get $k))",
      "    (block $none",
      "      (loop $walk",
      "        (br_if $none (ref.is_null (local.get $f)))",
      "        (local.set $depth (i32.add (local.get $depth) (i32.const 1)))",
      "        (if (i32.eq (struct.get $Frame $tag (ref.as_non_null (local.get $f))) (i32.const 1))",
      "          (then",
      "            (local.set $m (ref.cast (ref $Mark) (ref.as_non_null (local.get $f))))",
      "            (if (i32.eq (struct.get $Mark $effect (local.get $m)) (local.get $effect))",
      "              (then",
      "                (local.set $cs (struct.get $Mark $clauses (local.get $m)))",
      "                (local.set $i (i32.const 0))",
      "                (block $noclause",
      "                  (loop $find",
      "                    (br_if $noclause",
      "                      (i32.ge_u (local.get $i) (array.len (local.get $cs))))",
      "                    (local.set $c (array.get $Clauses (local.get $cs) (local.get $i)))",
      "                    (if (i32.eq (struct.get $Clause $op (local.get $c)) (local.get $op))",
      "                      (then",
      "                        (return_call_ref $Code",
      "                          (local.get $arg)",
      "                          (ref.null $Value)",
      "                          (struct.new $Cont (local.get $k) (local.get $depth))",
      "                          (struct.get $Clause $env (local.get $c))",
      "                          (struct.get $Frame $next (ref.as_non_null (local.get $f)))",
      "                          (struct.get $Clause $code (local.get $c)))))",
      "                    (local.set $i (i32.add (local.get $i) (i32.const 1)))",
      "                    (br $find)))))))",
      "        (local.set $f (struct.get $Frame $next (ref.as_non_null (local.get $f))))",
      "        (br $walk)))",
      -- Nothing in the program handles it, so it is an import. An import
      -- returns once, which makes a host effect one-shot.
      "    (return_call $ret (call $host (local.get $op) (local.get $arg)) (local.get $k)))"
    ]
