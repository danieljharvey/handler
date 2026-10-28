# Gaps found porting It Is The Egg

What the language lacked, or did that surprised, while porting the rules in
`types/`, `data/` and `logic/`. Each entry says where it bit, what the port
does instead, and what that cost.

## 1. Fixed: an alias that names another named type was a different type, and the check was one-way

**Fixed** in the compiler: a name that only renames another name is looked
under before two names are called different. See
`test/cases/passing/an-alias-of-a-named-type-is-that-type`. The game's
signatures still spell the types out, and can use the names now.

**What happened.** `type intbox = box<int>` is not `box<int>`. A value the
signature calls `intbox` is refused where `box<int>` is wanted:

```
type box<a> = { held: a }
type intbox = box<int>

let get b: box<int> -> int = b.held;
let f b: intbox -> int = get b;
f { held: 1 }
```

```
[error]: cannot match box<int> with intbox
   5 │ let f b: intbox -> int = get b;
```

The other way round compiles, which is why this looks like a bug and not a
rule:

```
type box<a> = { held: a }
type intbox = box<int>

let make n: int -> intbox = { held: n };
let get b: box<int> -> int = b.held;
get (make 1)
```

The same happens with a variant, and there no direction works:

```
type list<a> = < Nil, Cons: { head: a, tail: list<a> } >
type ints = list<int>

let rec total xs: ints -> int =
  match xs with { Nil -> 0, Cons c -> c.head + total c.tail };
total (Cons { head: 1, tail: Nil })
```

```
[error]: cannot match ints with list<int>
   5 │   match xs with { Nil -> 0, Cons c -> c.head + total c.tail };
```

ROADMAP's "Types have names now" says two names are one type only when they
are one name. But `test/cases/passing/type-alias-names-a-record` says an alias
"is not a new type", and a rule would not hold in one direction only.

**Where it bit.** Every alias the original has for a Matrix, an Array or a
Map: `Board` and `RenderMap` (`types/board.hnd`), `PathMap`
(`types/path_map.hnd`), `PathList` (`types/path_list.hnd`), `TileMap`
(`types/tile.hnd`), `RenderItem`, `RenderArray` and `JSONBoard`
(`types/board.hnd`). The first build of `logic/board.hnd` failed on
`replace_tile`, whose signature said `board` and called the grid's `set`.

**Workaround.** None of these has a name. Each signature says `grid<tile>`,
`grid<bool>`, `list<path_entry>`, `table<int, tile>`,
`generic_render_item<tile>` or `list<list<json_tile>>`. A comment says which
PureScript name each one is.

**Cost.** 108 places in `types/`, `data/` and `logic/` spell out one of
these types where the original has a name, most of them `grid<tile>` for
`Board`. The original's type names now appear only in comments.

## 2. Fixed: a binding that calls a function "runs something", so a library cannot have a computed constant

**Fixed**: a binding may call a function. Whether the function performs is
the typechecker's to say, so a library binding whose call performs is an
error that names the effect, and a binding in the entry file that performs
is checked with the entry point, the way it was. `tile_resources` and
`sprite_resources` are constants now, and `default_player` is built with
`create_coord` and `create_current_frame`, as the original builds it. A
binding that writes `perform` or `handle` still runs something. The tile
set is still a nest of `Cons`, because there is no list literal. See
`test/cases/passing/a-library-constant-built-by-calls`.


**What was missing.** A file another file imports may only bind values, and
a binding whose value calls a function counts as running something. A test
may not use one either: `the test "the tile set" uses tile_resources, and
binding tile_resources runs something, so a test cannot have it`. Building a
record, a case or a spread does not count. Calling `create_coord` does.

**Where it bit.**
- `types/player.hnd`, `default_player`: the original builds it with
  `createCoord` and `createCurrentFrame`.
- `data/tile_set.hnd`, `tiles`, and `data/player_types.hnd`, `player_types`:
  the original builds each with `M.fromFoldable`.
- `tileResources` and `spriteResources`, which map over those.
- The spec fixtures made by calls, such as `collectableBoard` in the Action
  spec and `testGameState` in the TakeTurn spec.

**Workaround.**
- `default_player` is written out as a record literal.
- The two tables are written out as `{ same: .., entries: Cons { .. } }`
  literals, not built with `from_list`.
- `tile_resources`, `sprite_resources` and the board fixtures are functions
  of `unit`, called as `collectable_board ()`.

**Cost.** The tile set is a 320-line nest of `Cons`, where the original has
a flat list. Fixtures read as calls. The rule also gets in the way of what a
library usually holds: a constant built from smaller ones.

## 3. Fixed: a match has no wildcard arm

**Fixed**: `_` may be the last arm of a match on cases, and stands for every
case the arms before it do not name. `player_value` uses it now. The last
arm for a case that is named still takes every value of that case, so `Dot 0
-> .., _ -> ..` with no `Dot n` arm is still refused: `_` covers cases, not
the values a test missed. `_` binds nothing, and needs a declared type to
know what is left. See `test/cases/passing/a-wildcard-arm-covers-the-rest`.


**What was missing.** No `_ ->`. Every case is named, or the match is a
match on literals, whose last arm binds a name.

**Where it bit.**
- `player_value` in `types/player_type.hnd`: eight arms where the original
  has five.
- `do_tile_action` in `logic/action.hnd`: six arms where the original has four.
- `to_collectable_score` and `is_turning` in `logic/take_turn.hnd`.
- `calc_next_action` in `logic/take_turn.hnd`: seven clauses that each
  overlap with `_` became nested matches and `if` chains over `==`.
- `check_movement_tile` in `logic/movement.hnd`, `just_split` and
  `is_collidable` in `logic/collisions.hnd`: each tests one case with `==`
  instead.

**Workaround.** List every case, or compare with `==` when the type can be
compared.

**Cost.** Small, but it is in most modules. A variant that gains a case now
needs every such match edited, where `_` would have covered it.

## 4. Fixed: `==` between two values that only a later argument could type

**Fixed** in the message only: it now ends `A signature on the function it
is in, or a named function with one, says what it is`. Reading the argument
first, so that the lambda needs no help, is not done.


**What happened.** A lambda passed to a generic function is read before the
argument that would fix its parameter's type. So
`nub_by (\a -> \b -> a.k == b.k) (three ..)` is refused: `== has to know
what it compares, and the type is not known here`. When one side is already
known, as in `\i -> i.action == Go`, it is fine.

**Where it bit.**
- The `nub_by` test in `lib/list.hnd`.
- `createRenderMap` in `logic/render_map.hnd`, which compares two tiles
  with `a /= b` inside `Mat.zipWith`.

**Workaround.** A named function with a signature: `same_k` and
`tile_changed`. `is_other_teleport` in `logic/movement.hnd` is the original's
own `filterFunc`, which already had a signature.

**Cost.** One helper binding wherever two unknowns are compared. It is
cheap once known, but the error does not say that a signature would fix it.

## 5. No ordered map, and the path finder depends on the order

**What was missing.** `Data.Map` keeps its keys in order. `lib/map.hnd`'s
table has only an equality test, so it keeps the order things were put in.

**Where it bit.** `PathList`, in `types/path_list.hnd`, is a
`Map SmallCoord (NonEmptyArray SmallCoord)`. The path finder reads its
values in key order (`listToItems`, `getPreviouslyFound`). `unionWith` also
keeps the left path when two are the same length. So which path is found,
and which way a blade turns, depends on that order.

**Workaround.**
- PathList is its own list of `{ key, value }` entries, kept sorted by
  `small_coord_before`, the derived `Ord` written out.
- The Semigroup's `unionWith` is a merge of two sorted lists.
- `NonEmptyArray` is a `list`, never empty by construction.

**Cost.** A second map, about 40 lines, beside the library's. Every Ord the
original derives has to be written by hand where it matters.

## 6. A test has ten million steps, and lists are all there is

**What was missing.** `Compiler.Test` stops a test after 10,000,000 machine
steps, and nothing changes that. The language has no array or hash map, so
`elem` and `nub` on a list cost a walk each time.

**Where it bit.** PathFinder's "Finds in big board": a 20 by 20 board,
searched to depth 20. The faithful port did not finish. `iteratePathList`
takes `nubEq` of every square on every path found so far, then checks four
neighbours of each path's end against that list. By about depth 16 that is
several hundred squares per round.

**Workaround.** `iterate_path_list` asks only whether a square is on a path.
So it numbers the found squares row by row, sorts the numbers, and marks
them on a grid in one pass. Each neighbour is then one grid lookup. The
answers are the same, because a square off the grid is never open and so is
never looked up. `find_adjacent`, `item_list_to_new_list` and
`get_previously_found` are kept as the original has them, for anything that
wants them.

`sort_by` in `lib/list.hnd` was an insertion sort, which is quadratic. It is
now a stable bottom-up merge sort, and its old tests still pass.

**Cost.** About 60 lines in `logic/path_finder.hnd` that the original does
not need. The headroom is small: the big-board test passes, but searching
the same board to depth 25 for a square it cannot reach does not finish
inside the budget. A test that must be fast shapes the code.

## 7. `%` is a remainder, and differs from PureScript's `mod`

**What happened.** `%` keeps the sign of the number divided, and
`7 % 0` is `7`. PureScript's `mod` on an `Int` never goes below zero, and
`mod x 0` is `0`.

**Where it bit.** `getTileByCoord` (`logic/board.hnd`),
`correctMapOverflow` (`logic/movement.hnd`), `overflow`
(`logic/path_finder.hnd`) and `getPlayerCoordList`
(`logic/render_map.hnd`). Each wraps a coordinate that can go below zero.

**Workaround.** `modulo` in `lib/number.hnd`, with tests.

**Cost.** One helper. It is easy to write `%` out of habit and be wrong
only for negative coordinates.

## 8. No `Number`

**What was missing.** No floating point.

**Where it bit.**
- `calcMoveAmount` (`logic/movement.hnd`) is
  `floor (1.0 / 64.0 * speed * 20 * time)`.
- `toRadians` (`types/render_angle.hnd`) and the canvas translations in
  `Egg.Logic.Board` use Numbers too.

**Workaround.**
- `calc_move_amount` is `floor_div (speed * 20 * time) 64`. A 64th is exact
  in a Number, so the answer is the same. The spec's four checks of it pass.
- The other two only serve the canvas, so they are left out.

**Cost.** None for the rules.

## 9. No tuples, and a case carries one value

**What was missing.** No `Tuple`. A constructor carries one value, not
several.

**Where it bit.**
- Collisions' `Tuple Player Player` is `pair<player>`, `{ first, second }`.
- `Turning Clockwise Int` is `Turning { clockwise, angle }`, and the same
  goes for `Resize` and `ResizeWindow`.
- `CurrentFrame Max Current` is `{ maximum, current }`.
- `SmallCoord Int Int` is `{ x, y }`.

**Workaround.** A record for each.

**Cost.** Small. The field names are invented, and a pattern names them.

## 10. No type classes

**What was missing.** No `Show`, `Eq`, `Ord`, `Semigroup`, `Monoid` or
`Functor` instances.

**Where it bit.** Everywhere a module derives or defines one.

**Workaround.**
- Each `Show` is a function: `show_action`, `show_coord`, and so on. Numbers
  as text come from `lib/text.hnd`, added for this port.
- `<>` on `Coord`, `SmallCoord` and `PathList` is `add_coord`,
  `add_small_coord` and `append_path_list`.
- `foldMap` over PathLists is `fold_map_path_list`.
- `Eq` is `==`.
- `Ord` is written out where order matters: `small_coord_before`, and
  `shorter_first` for `compareNEALengths`.
- `map` over a Matrix is `indexed_map`.

**Cost.** Moderate. Each instance is a named function, and every use names
it.

## 11. Fixed: a case name that is not imported becomes a new open variant

**Fixed** in the loader: a case a file uses, and neither declares nor
imports, is an error when a type the file can reach through its imports has
a case by that name. The error names the type and the file to import it
from: `Some is not imported. It is a case of option, from
examples/egg/lib/option.hnd, so import it from there`. A case that no file
declares is still a variant of its own. See
`test/cases/failing/import-a-case-it-does-not-import`.


**What happened.** `logic/board.hnd` imported `list` and `Nil` but not
`Cons`. A test there built `Cons { .. }`. That did not say "Cons is not in
scope". The variant was undeclared and open, and the error was a screen of
expanded types:
`cannot match <Cons: {head: list<tile>, ..}, Nil: unit> with <Cons: {head:
<Cons: {head: {action: <Collectable: int, ..`.

**Workaround.** Import `Cons`.

**Cost.** Minutes, but every missed import of a case name will look like
this.

## 12. Fixed: a type name that is not in scope is a type variable

**Fixed**, in two parts. A name a signature uses as a variable is an error
in the loader when a type the file reaches through its imports has that
name: `the type shape is not imported. It is from shapes.hnd, so import it
from there`. A name nothing declares is still a variable, and when it is
longer than one letter the message about it now ends `No type called
path_map is declared or imported here`. See
`test/cases/failing/import-a-type-it-does-not-import` and
`a-signature-names-a-type-nothing-declares`.


**What happened.** After the `path_map` alias was removed, a signature still
said `path_map -> small_coord -> bool`. The name was taken as a fresh type
variable: `the signature says path_map, which is any type, but the body
needs {height: int, rows: ..}`. A misspelt or unimported type name in a
signature is not an error about the name.

**Where it bit.** `check_square` in `types/path_map.hnd`.

**Cost.** Minutes. The message does say "any type", which is the clue.

## 13. Fixed: type declarations must all come before the first `let`

**Fixed** in the parser, the printer and the editor grammar. A type or an
effect may come between bindings in the block a file is, and the printer
puts it back where it was. A case with no payload may be used above its
type: when a type comes late, the file is read again knowing every type's
cases. Inside an expression a declaration is still an error, which now
says so. See `test/cases/passing/a-type-after-a-binding`.


**What happened.** A `type` after a `let` is `keyword type is not a name`.

**Where it bit.** Only when trying things out. A file's types sit at its
top, away from the functions they serve.

**Cost.** Small.

## 14. Fixed: a record holding a function joined the effects of every caller

**Fixed** in the compiler: a record, a spread or a case built only from
values is a value, and is generalised the way a function is. See
`test/cases/passing/a-record-of-values-is-generalised`.

**What happened.** The first build of `main.hnd` failed with "cannot build
an infinite effect row". A tile table is a record with a `same` function in
it, built with a spread, and only a `Var`, a literal or a lambda was
generalised. So the table kept one effect row for every use, and every
function that looked in it had its effects joined to every other's, until
the play loop, which handles its own effects, made the row contain itself.

**Where it bit.** `data/tile_set.hnd`'s `tiles`, through
`initialise_game_state`, once the loop in `main.hnd` called the rules under
three handlers.

**Workaround.** None now. Before the fix, a signature on the table would
not have helped, because a signature does not generalise a binding that is
not a value.
