# The platformer

A port of the platformer in `~/git/grid-game/platformer`, a Rust game that
runs in a browser through wasm-bindgen. Several eggs of different kinds start
a level, and the player switches between them and nests them into one to
win. See its `DESIGN.md`.

```
just platformer-web
```

Then open `http://localhost:8080/`. The arrows, or A and D, walk. Up, W or
space jumps. Tab moves to the next egg, and so does a click on an egg or on a
badge.

## What is here

| File | What | From |
| --- | --- | --- |
| `levels/convert.mjs` | Writes `levels/levels.hnd` from the JSON levels. | `public/levels/*.json` |
| `levels/levels.hnd` | The eight levels, a character for each cell. Do not edit it. | |
| `tiles.hnd` | The tiles, which are solid, and how each is drawn. | `tiles.rs` |
| `board.hnd` | A level as a grid of cells. Every lookup wraps, because the board is a torus. | `grid.rs`, `level.rs` |
| `physics.hnd` | How an egg moves: gravity, walking, jumping, feet set in, and the wrap. The heavy egg smashes crates, the bouncy egg never comes to rest, and the float egg falls slowly. | `step_active_player` and `crush_crates` in `game.rs` |
| `game.hnd` | The game's state, and a step: Tab, the waiting eggs fall, the egg moves, then plants, switches, the goal, the splitter, teleporters, nesting, the night door, doors, plates and cacti. | `GameState` in `game.rs` |
| `enemies.hnd` | The blades: a saw turns back at a wall or a ledge, a drifter walks off a ledge and works switches and plates, and an up-down saw rides its track. | `Enemy` and `step_enemies` in `game.rs` |
| `browser.hnd` | The game loop, the levels in order, and the three effects a host serves. | `app.rs`, `web/` |
| `routes.hnd` | Each level that can be finished, finished by the original's route of keys. | `every_built_in_level_can_be_finished` in `game.rs` |
| `web/` | The page, the worker the game runs in, and a server. | `web/` |

The tests are beside the code, and several are `game.rs`'s own. In
`physics.hnd`: `walks_off_the_right_and_returns_on_the_left`,
`walking_into_a_hole_never_steps_over_it`,
`a_jump_gets_into_a_one_cell_gap_across_from_the_shaft`,
`a_corner_slip_never_gets_through_a_wall_or_a_pinch`,
`a_float_egg_jumps_higher_but_not_past_four_tiles`,
`a_float_egg_falls_slowly`, `a_float_egg_glides_further_off_a_ledge`,
`a_bouncy_egg_never_comes_to_rest` and `a_bigger_drop_gives_a_bigger_bounce`.
`game.rs` has no test of a heavy egg, so `game.hnd` has two of its own. In
`game.hnd`:
`an_egg_falls_through_the_door_the_switch_under_it_opens`,
`the_goal_and_the_collectables_want_the_egg_on_them_not_near_them`,
`a_switch_latches_and_fires_once_per_arrival`,
`a_switch_inverts_rather_than_opens`, `colours_are_separate_circuits`,
`a_split_block_unpacks_a_nested_egg`,
`a_split_block_spreads_the_freed_eggs_out`,
`a_split_block_holds_off_until_you_step_off_it`,
`an_inactive_egg_falls_when_the_door_under_it_opens`,
`an_egg_that_lands_on_another_nests_into_it`,
`a_death_sends_every_egg_back_to_its_start`,
`a_parked_egg_holds_a_plate_down`,
`a_door_will_not_shut_on_an_egg_standing_in_it`,
`taking_an_egg_freezes_the_one_you_leave`,
`the_letterbox_demo_opens_with_a_jump_into_a_slot`,
`the_camera_settles_on_the_active_egg`,
`switching_eggs_eases_the_camera_across`,
`the_camera_follows_over_a_seam_rather_than_across_the_board`,
`an_egg_in_view_is_its_own_button`,
`an_egg_off_the_side_becomes_a_badge_on_that_edge`, and
`a_night_egg_is_out_of_reach_until_night_has_been_seen`,
`a_rotated_egg_falls_through_the_door_its_switch_opens`,
`a_climbing_egg_holds_the_camera_through_a_corner` and
`switching_to_a_climbing_egg_turns_the_board_back_to_its_surface`.
`game.hnd` also checks what `notes/sticky-egg.md` says was verified by
hand: a lap of the inside of a room and of the outside of a block, round
every corner and never in a wall, and that a diagonal pinch is a barrier.

## The boundary

The game runs in a worker, as the egg's does, and `run()` does not return.

| Effect | Operation | What the host does |
| --- | --- | --- |
| `canvas` | `frame: scene -> unit` | Draws a whole frame around the camera, twice the size: the cells in view, looked up wrapped so the far side of the board shows past an edge, then every copy in view of every egg of the live layer, each with a CSS filter for its tint. It also shows the level's name and the score, the sky, the night's cast, a red flash after a death, and a word when a level is won. jco names a WIT field in JavaScript's way, so `cam-x` is `camX`. |
| `keys` | `held: unit -> input` | Says whether left and right are held, whether jump or Tab was pressed since it last asked, whether there was a click and where, and how big the view is. The game finds which egg a click is on. |
| `clock` | `sleep: int -> unit` | Waits until that many milliseconds after it last woke. |

**The page draws between steps.** The game steps sixty times a second on
the worker's clock, and the screen asks for a picture on its own, at sixty
or a hundred and twenty. Drawing the newest frame showed a step once, twice
or three times as the two clocks drifted, which was a stutter the original
does not have: it steps inside `requestAnimationFrame` by the time a frame
took. So each frame carries the time its step ran, on the clock the page
shares, and the page draws the moment one step ago, between the two frames
around it. A sprite that jumped, through a teleporter or a death, is drawn
where it is, and a new level or a swap of layer starts afresh. Simulated at
120 Hz with steps 2 ms out either way, the egg went from moving 3 or 4
pixels every other picture to about 1.6 pixels every picture.

Three more things the original's shell does, the page does too. Positions
and the camera arrive in 256ths of a pixel, so drawing between steps is
not drawing between whole pixels: that halved what unevenness was left. The
canvas only changes size when the window does, since a new size clears it
and makes it again. And a picture with a CSS filter is recoloured once for
each filter and drawn from that copy, the way `canvas.rs` keeps a tinted
copy, since a canvas filter costs a pass on every draw and the night puts
one on everything.

The original's `Platform` and `Renderer` traits are the rest of what the
boundary will need: storage, picking and saving a level file, the window's
size, touch, and the 18 drawing calls. A draw call can be a variant now, since
a declared variant crosses the boundary.

## Numbers

There is no floating point, so a position is in 256ths of a pixel, and the
game steps sixty times a second. The original steps by the time a frame took.
Each speed is the original's, turned into those units, and the tests use the
original's own positions in pixels times 256. A bounce keeps 85 hundredths
of the speed, where the original keeps 0.85 of it. A step takes about 0.17 ms
in Node.

## What is still to port

In about the order they depend on each other:

1. What is left of the camera. Done: twice the size, following the egg the
   player moves a fifth of the way each step, the short way over a seam, and
   the board turning so that egg's down is down the screen. Still to do: the
   shake after a death.
2. What is left of several eggs. Done: Tab, eggs solid to each other,
   waiting eggs that fall, nesting on touch, the splitter, winning with one
   egg, a click on an egg to take it, and a badge on the nearest edge for an
   egg the view cannot show. Still to do: the touch controls, which come
   with the editor's.
3. What is left of the tiles. Done: plants, the goal, switches, plates,
   doors, teleporters, the night door and the night layer, cacti and the
   splitter. Still to do: a teleporter's turn, which sets the gravity an egg
   comes out with, and the confetti and the shattered shell.
4. Every kind of egg. Done: the heavy, bouncy and float eggs, gravity that is
   not down, and the sticky egg. A start tile's turn sets an egg's gravity, a
   turned teleporter sends an egg out its way, and walking, jumping, falling,
   standing, bouncing and the corner slip all go along an egg's own gravity.
   The sticky egg crawls into a wall and up it, pivots round the end of a
   surface rather than falling off, stops where two blocks touch at a corner,
   and keeps to the empty region it is in. Each corner is a beat of 13 steps
   while the board turns 90 degrees round it.
5. What is left of the corner slip. Done: a walk stopped by a corner slips
   up to 8 pixels into a gap one cell high, so a jump up and across into one
   lands. 27 of the 36 steps of that jump get in, as in the original. Still
   to do: the same with sideways gravity, `slip_y`.
6. Enemies. Done: the three blades, each in its own layer, through
   teleporters, a drifter's weight on switches and plates, no door shutting
   on a blade, and a blade sending every egg back to its start.
7. The level menu and the title. A won level already goes on to the next
   after 1.8 seconds.
8. The editor, touch controls, and saving.

## The levels, played by the original's routes

`game.rs`'s `every_built_in_level_can_be_finished` plays each level by a
route of keys and checks that it is won. `routes.hnd` plays the same routes,
a level to a test, and Letterbox, Crate Escape, Doorman, Washing Line,
Zigzag and Ceiling are all won. Larder and Featherweight have no route in
the original either.

A trace of Zigzag beside the original's, every thirty steps, keeps the egg
the player moves within a pixel or so of the original's to the end. Its
drifter strays by up to eighteen pixels, most likely because gravity is 156
256ths a step and not 156.44, and it still throws the switch in time.

## Gaps

What the port has found in the language so far.

**A case whose arms all test needed its own last arm, even after `_`.** In
`is_solid`, `Door { state: Closed } -> true, _ -> false` was refused: the
door's only arm tests, and `_` did not count for the doors it leaves. It
counts now. See "What an arm may say" in the roadmap.

**A case after a case name needs brackets.** `Switch (Pink)`, not
`Switch Pink`. That is the rule a pattern has had since cases could be in
one, so a payload is never mistaken for the next argument.

**No floating point.** See "Numbers" above. The board turns by an angle in
hundredths of a degree. The game needs its sine only to place a click on a
turned board, so it has a table of the sine of each whole degree, and draws
a straight line between them.

**A frame was wider than the boundary would take.** The canonical ABI
flattens sixteen words of an argument at most, and the frame grew to
seventeen with the board's angle. The compiler refused it, and said it was a
function or a variant. It writes a wide argument into memory now, as the ABI
says. See "What the boundary really costs" in the roadmap.

**A test may not perform anything nothing in it handles, even what it never
reaches.** The test of the first frame stops at the first frame, but `play`
also asks for keys and sleeps, so the test handles both.

**`==` in a local function needs a signature.** `let one g1 d = .. d.night ==
g1.night ..` inside `apply_doors` was refused, because `==` has to know what
it compares and a local function's parameters are not known yet where it is
checked. The fix is a signature on the local function, which a local `let`
takes the same way a top level one does.

**A type and an operation may not share a WIT name.** `type frame` beside
`frame: frame -> unit` is now refused with a message that names both, rather
than by `wasm-tools`. The type is `scene`.

**Tab goes round the eggs in their order, not the original's list.** The
original keeps every egg in one list and an index into it. Here the egg the
player moves is apart from the rest, which wait in the order Tab reaches
them, so the egg left goes to the back. That is the same cycle, except for
the eggs a splitter frees: the original puts them at the end of its list, and
here they go at the end of the waiting eggs.

**A test had ten million steps, and a step of the game takes about 3,000.**
It has a hundred million now. The egg port found this first. Here it bit
`a_jump_gets_into_a_one_cell_gap`, which tries 36 jumps of 160 steps each in
each direction: twice the old budget.
Each jump now stops ten steps after the egg first lands again, since after
that nothing it holds can change where it ends up. That gives the same 27 of
36 as running them all the way, checked with `--run`, which has no budget.
The corner slip itself also looks at the two slots it could reach before it
tries any of its 16 offsets, which is the same answer for less work.

**The sticky egg's region is a flood fill, so it is kept.** The original
floods the empty cells the sticky egg can reach every step. That is cheap in
Rust and dear here, so the game keeps the region, and floods again only when
the board changes or the egg leaves it. Comparing two boards with `==` is far
cheaper than the flood.

**The cells are met column by column.** `from_grids` in `game.rs` goes down
each column in turn, and that order is which egg play starts with, the
order Tab goes round, and which way each blade sets off. The port went row
by row, and no test said so until Zigzag's route started with the wrong egg.
`by_column` in `board.hnd` is the original's order.
