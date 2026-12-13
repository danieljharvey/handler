# A JSON parser

`json.hnd` parses JSON the plain way the language allows today. Its tests
and benches are beside the code.

```
compiler --test examples/json/json.hnd
compiler --bench examples/json/json.hnd
```

`parse` answers `Parsed json` or `Failed { at, why }`. A parse error is the
effect `bad_json`, and `parse` handles it.

## Typed values: `codec.hnd`

`codec.hnd` turns JSON into values of your own types, and back. It has two
classes:

```
class Decode a { decode: Json -> Decoded<a> }
class Encode a { encode: a -> Json }
```

It has instances for `Bool`, `Int`, `Int64`, `Float`, `String`, `Option<a>`
and `Array<a>`. A record's decoder reads each field with `field`, which
stops the decoder through an effect when the field is missing or of the
wrong type. So the decoder is written as if every field were there:

```
instance Decode User {
  decode j =
    decoding (\u ->
      User {
        id: field "id" j,
        name: field "name" j,
        age: field "age" j,
        email: field "email" j,
        tags: field "tags" j
      })
}
```

The type to decode into comes from where the result goes:
`let user : Decoded<User> = from_text text`. An error says where it
happened, for example `tags: item 1: expected a string`. `render` writes
JSON text, so `from_text (render (encode user))` gives the user back.

| Bench, wasmtime | Size | Time |
| --- | --- | --- |
| Text to users | 4096 users | 137 ms |
| Users to text | 16384 users | 240 ms |

Two limits showed up while writing it:
- A helper for "a whole number of either width" cannot be one function. A
  literal or `truncate` settles to one width per binding, and no class
  covers `Int` and `Int64`. Each instance says its own width.
- Every number is a `Float` in the `Json` value, as in `JSON.parse`, so an
  `Int64` field above 2^53 loses its low bits. A reader that keeps the
  digits of a whole number would fix this.

## What it leaves out

| Left out | Why |
| --- | --- |
| `\uXXXX` | `from_code` makes it possible now. The parser does not read it yet. |
| Raw control characters in a string | Not refused, as the standard says they must be. |

## How fast it is

Times from `--bench` on wasmtime, against `JSON.parse` in Node
on the same text. One record is
`{"id": 12345, "name": "widget", "ok": true, "tags": ["a", "b"], "gone": null}`.

| Input | Size | First version | Growth | Now | Growth | `JSON.parse` | Now slower by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| An array of objects | 16384 records, 1.3 MB | 737 ms | ×8.0 | 129 ms | ×4.5 | 4.0 ms | 32× |
| An array of numbers | 65536 numbers, 0.46 MB | quadratic | ×12.6 | 29.0 ms, as floats | ×4.2 | 0.6 ms, from its rate | 48× |
| A long string | 8.4 MB | 352 ms | ×3.9 | 59.8 ms | ×4.0 | 3.5 ms | 17× |
| A long string with escapes | 0.52 MB | 1.49 s | ×15.3 | 6.6 ms | ×3.9 | 0.47 ms, from its rate | 14× |
| A long string with one `é` | 8.4 MB | quadratic | ×15.9 | 224 ms | ×4.0 | | |

"Now" is after an array and a string got room to grow, a string got a
cursor, and the parser reads `Char` values with `char_at`. See
"Language support" below.

The growth column is the time against the size a quarter as big. ×4 is
linear and ×16 is quadratic. Four of the five inputs were quadratic, and
none is now.

## Where the time goes

Each cost has a small bench of its own, so a number belongs to one cause.

1. **`push` copies the whole array.** An array of n values costs n²/2
   copies. `push` one at a time: 16384 values in 145 ms, ×15 a step. A cons
   list of 16777216 values takes 417 ms, ×4 a step. The parser with a cons
   list in place of the array: the objects take 188 ms, not 737 ms. The
   numbers take 18.3 ms, not 322 ms. Both become linear.
2. **`++` copies both sides.** A string built one piece at a time is
   quadratic: 65536 appends take 144 ms, ×11 a step. Every escape adds one
   piece, so the escapes input is quadratic.
3. **`take` and `drop` count characters.** On a string that is all ASCII,
   both are O(1). One other character makes `$charOffset` scan from the
   start, so the character at `i` costs O(i) and the whole parse is
   quadratic.
4. **A character is a string.** `char_at` makes two `$Str` structs, and
   each test is a string compare. The scan costs 40 ns a character. The
   same loop on an int costs 4.8 ns a step.

The input is built inside each bench. That cost is small: 4194304 records
take 67 ms.

## Language support that would help, most needed first

| Support | Fixes | Measured gain |
| --- | --- | --- |
| Done: an array has room to grow, so `push` writes in place. See ROADMAP.md, "An array has room to grow". | 1 | Objects 772 ms to 176 ms, numbers 326 ms to 20.5 ms, at 16384. Both linear. |
| Done: a non-ASCII string keeps a cursor. See ROADMAP.md, "A string remembers where it was". | 3 | 32 KB with one `é`: 510 ms to 0.6 ms. |
| Done: a string has room to grow, so `acc ++ piece` writes in place. See ROADMAP.md, "A string has room to grow". | 2 | Escapes: 1.51 s to 25 ms at 65536, linear. |
| Done: `Char`, and `char_at` with no option when a match takes it apart. See ROADMAP.md, "A character is a `Char`". | 4 | The long string: 331 ms to 60 ms at 8 MB. |
| Done: `Float`. A number is a `Float` read by `parse_float`, so `1.5` and `1e3` parse, as in `JSON.parse`. See ROADMAP.md, "A float is a `Float`". | Numbers | Correct answers. Numbers cost 1.6x the old int reader. |
| Done: a character from its code, `from_code`. | `\uXXXX` | Correct answers, not speed. |
| Done: `Int64`, with `parse_int64`. The parser still reads every number as a `Float`, as `JSON.parse` does. | IDs past 2^53 read exactly, once a program asks for one | Correct answers, not speed. |

The int loop at 4.8 ns a step is a compiler matter, not a language one. A
self tail call is a `return_call`, not a loop, and `%` is a call to
`$remainder`.
