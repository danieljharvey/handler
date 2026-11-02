# Gaps found porting It Is The Egg

What the language lacked, or did that surprised, while porting the rules in
`types/`, `data/` and `logic/`. Each entry says where it bit, what the port
does instead, and what that cost.

The gaps the compiler has since fixed are in ROADMAP.md, under "What the
port fixed" in "It is the egg".

## 1. No ordered map, and the path finder depends on the order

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

## 2. A test had ten million steps

**What was missing.** `Compiler.Test` stopped a test after 10,000,000 machine
steps, and nothing changed that. It is 100,000,000 now, since the platformer
port needed more. The language had no array or hash map when
the port was written, so `elem` and `nub` on a list cost a walk each time.
It has an immutable array now (see "An array, and option built in" in
ROADMAP.md). The grid and the tables use it, and so does the workaround
below.

**Where it bit.** PathFinder's "Finds in big board": a 20 by 20 board,
searched to depth 20. The faithful port did not finish. `iteratePathList`
takes `nubEq` of every square on every path found so far, then checks four
neighbours of each path's end against that list. By about depth 16 that is
several hundred squares per round.

**Workaround.** `iterate_path_list` asks only whether a square is on a path.
So it numbers the found squares row by row, sorts the numbers into an
array, and looks for each neighbour by halving. The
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

## 3. `%` is a remainder, and differs from PureScript's `mod`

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

## 4. No `Number`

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

## 5. No tuples, and a case carries one value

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

## 6. No type classes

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
