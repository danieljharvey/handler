# The platformer

A port of the platformer in `~/git/grid-game/platformer`, a Rust game that
runs in a browser through wasm-bindgen. Several eggs of different kinds start
a level, and the player switches between them and nests them into one to
win. See its `DESIGN.md`.

```
just platformer-web
```

Then open `http://localhost:8080/`. The game opens on level one. The
arrows, or A and D, walk. Up, W or space jumps. Tab moves to the next egg,
and so does a click on an egg or on a badge. Esc, or the button in the top
right corner, opens the level menu: up and down choose, a number key plays
that level, and Enter, space or a click plays the one chosen. A won level
hands over to the next after 1.8 seconds, or at once on Enter.

On a touch screen, drag anywhere to walk, from where the finger landed, and
tap anywhere to jump. Rest a finger on an egg, or its badge, for 220
milliseconds to take it: a ring round the egg fills while it waits.

E, or the menu's last row, opens the level editor on the board's layers.
Click a palette tile, or press a number key, to pick it, with 0 for the
tenth. Click or drag on the board to paint, and click a tile again to turn
it. N goes to the other layer, C clears the layer, S saves, L loads a level
file, Enter plays the board, and M or Esc opens the menu.

## What is here

| File | What | From |
| --- | --- | --- |
| `levels/convert.mjs` | Writes `levels/levels.hnd` from the JSON levels. | `public/levels/*.json` |
| `levels/levels.hnd` | The eight levels, a character for each cell. Do not edit it. | |
| `tiles.hnd` | The tiles, which are solid, and how each is drawn. | `tiles.rs` |
| `board.hnd` | A level as a grid of cells. Every lookup wraps, because the board is a torus. | `grid.rs`, `level.rs` |
| `physics.hnd` | How an egg moves: gravity, walking, jumping, feet set in, and the wrap. The heavy egg smashes crates, the bouncy egg never comes to rest, and the float egg falls slowly. | `step_active_player` and `crush_crates` in `game.rs` |
| `game.hnd` | The game's state, and a step: Tab, the waiting eggs fall, the egg moves, then plants, switches, the goal, the splitter, teleporters, nesting, the night door, doors, plates and cacti. | `GameState` in `game.rs` |
| `bits.hnd` | The confetti a won level throws and the shell a dead egg shatters into: each bit flies out, falls and fades. | `Particle`, `spawn_burst` and `step_particles` in `game.rs` |
| `sine.hnd` | The sine and the cosine of an angle in hundredths of a degree, from a table. | |
| `enemies.hnd` | The blades: a saw turns back at a wall or a ledge, a drifter walks off a ledge and works switches and plates, and an up-down saw rides its track. | `Enemy` and `step_enemies` in `game.rs` |
| `touch.hnd` | The touch controls: a drag walks, a tap jumps, and a hold on an egg takes it. | `touch_start`, `touch_move`, `touch_end` and `read_stick` in `app.rs` |
| `app.hnd` | The app round the game: the level menu, the campaign from one level to the next, the title card, the win banner, and the level editor. | `App` in `app.rs` |
| `browser.hnd` | The loop, what a frame says, and the four effects a host serves. | `web/` |
| `routes.hnd` | Each level that can be finished, finished by the original's route of keys. | `every_built_in_level_can_be_finished` in `game.rs` |
| `web/` | The page, the worker the game runs in, and a server. `level-json.js` changes a level file to the port's strings and back, for `convert.mjs` and the worker. | `web/` |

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
`a_night_egg_is_out_of_reach_until_night_has_been_seen`, and in `app.hnd`
`the_campaign_runs_through_every_level_once_and_ends`,
`the_win_banner_offers_the_way_on_or_the_way_out`, and what
`the_app_runs_without_a_browser` checks of the editor. `app.hnd` also
checks what `notes/touch-controls.md` says was checked by hand: a drag
walks and stops back inside the dead zone, a tap jumps, a tap on an egg
jumps and does not take it, a hold on an egg takes it, and the button opens
the menu. Also in `game.hnd`:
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
| `canvas` | `frame: scene -> unit` | Draws a whole frame around the camera, twice the size: the cells in view, looked up wrapped so the far side of the board shows past an edge, then every copy in view of every egg of the live layer, each with a CSS filter for its tint. It also shows the level's name and the score, the sky, the night's cast, a red flash after a death that fades as the world shakes less, the confetti and the shell, and a word when a level is won. jco names a WIT field in JavaScript's way, so `cam-x` is `camX`. |
| `keys` | `held: unit -> input` | Says whether left and right are held, which other keys were pressed since it last asked, whether there was a click and where, whether the mouse button is down and where the mouse is, how big the view is, whether a level file has been read, and every finger on the screen or that came off it. A letter key comes as itself, in lower case. The game decides what a key means in the mode it is in, and finds which egg, menu row, palette tile or cell a click is on. |
| `clock` | `sleep: int -> unit` | Waits until that many milliseconds after it last woke. |
| | | A finger has a slot in shared memory: the page writes where it landed and where it is, and that it came off, and the worker frees the slot once it has handed that over. In play the page keeps every touch from the browser. In the menu and the editor it records none, and the browser makes mouse events from a tap, as in the original. |
| `files` | `save: level_data -> unit` | Writes the level as the original's JSON, keeps it in `localStorage` under `platformer-level`, and downloads it as `level.json`. |
| `files` | `pick: unit -> unit` | Asks the player for a level file. The page reads it into shared memory, since the worker sleeps in `Atomics.wait` and never hears a message, and the next `held` says it is there. |
| `files` | `picked: unit -> option<level_data>` | The level in the file read, or none if it is not a level. |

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

The original's `Renderer` trait is the rest of what the boundary will
need: the 18 drawing calls. A draw call can be a variant now, since
a declared variant crosses the boundary.

**The game throws the confetti, and the page shakes the world.** The bits
are in the game's state, as in the original, and each frame carries them
with an id, so the page draws them between steps as it does an egg. The
shake is how the original's render draws the flash's time left, so the page
draws it from `hurt`, the steps left of the flash. It is in pixels of the
window, before the board turns.

## Numbers

There is no floating point, so a position is in 256ths of a pixel, and the
game steps sixty times a second. The original steps by the time a frame took.
Each speed is the original's, turned into those units, and the tests use the
original's own positions in pixels times 256. A bounce keeps 85 hundredths
of the speed, where the original keeps 0.85 of it. A step takes about 0.17 ms
in Node.

## What is ported

All of the original is ported. In the order it was done:

1. The camera: twice the size, following the egg the
   player moves a fifth of the way each step, the short way over a seam,
   the board turning so that egg's down is down the screen, and the shake
   after a death.
2. Several eggs: Tab, eggs solid to each other,
   waiting eggs that fall, nesting on touch, the splitter, winning with one
   egg, a click on an egg to take it, and a badge on the nearest edge for an
   egg the view cannot show, and the touch controls.
3. The tiles: plants, the goal, switches, plates,
   doors, teleporters and their turn, the night door and the night layer,
   cacti and the splitter, and the confetti a win throws and the shell a
   death shatters into.
4. Every kind of egg: the heavy, bouncy and float eggs, gravity that is
   not down, and the sticky egg. A start tile's turn sets an egg's gravity, a
   turned teleporter sends an egg out its way, and walking, jumping, falling,
   standing, bouncing and the corner slip all go along an egg's own gravity.
   The sticky egg crawls into a wall and up it, pivots round the end of a
   surface rather than falling off, stops where two blocks touch at a corner,
   and keeps to the empty region it is in. Each corner is a beat of 13 steps
   while the board turns 90 degrees round it.
5. The corner slip: a walk stopped by a corner slips
   up to 8 pixels into a gap one cell high, so a jump up and across into one
   lands. 27 of the 36 steps of that jump get in, as in the original. An egg
   with sideways gravity slips the same way, with `slip_y`.
6. Enemies: the three blades, each in its own layer, through
   teleporters, a drifter's weight on switches and plates, no door shutting
   on a blade, and a blade sending every egg back to its start.
7. The level menu and the title: the app opens on level one and runs
   the list once, in order, a title card fades over each level, the win
   banner says what is next, and the menu lists the levels by name.
8. The editor: the palette, painting by click and drag, turning, the
   night door in both layers, the two layers, clearing, playing the board
   outside the campaign, and saving and loading a level file. The editor
   on a touch screen is the browser's mouse events from a tap, as in the
   original, so a drag does not paint there.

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

**No JSON reader.** A level file is the original's JSON, and the language
cannot read JSON or write it. So the host does: `web/level-json.js` turns a
file into the strings `levels.hnd` keeps a level in, and back. The game
writes the strings with `encode_tile`, the other way from `decode_tile`.

**A name may not be `take`.** `take` is the language's own, for strings, so
neither an operation nor a record field may have that name, and the
message did not say why. The operation is `picked`, and the field of a
gesture is `taking`.

**A `match` after `&&` needs brackets.** `a && match x with { .. }` was
refused with "keyword match is not a name".

**`!=` cannot compare an option with `None`.** `f.target != None` was
refused, because `None` alone does not say what it holds. A `match` does
the test.

**The original reads the saved level, and then loses it.** `App::new` loads
the board kept in storage, and `start` puts level one over it straight away.
So the port keeps a saved level, but does not read it back when it opens.

**The confetti's numbers are not the original's.** The original scatters
its bits by a 64 bit xorshift, and an int is 32 bits. `bits.hnd` uses Park
and Miller's generator, worked by Schrage's method so no product passes 32
bits. A burst has the same count, speeds, lives and sizes, but each bit
goes its own way.

**An egg that starts again under a blade dies again.** On Zigzag, a
drifter can stand on the first egg's start. Every egg goes back there, dies
on the next step, and so on until the drifter walks off: 14 steps once in a
run. The original's `check_deaths` puts the eggs back and leaves the blades
where they are too, so it should do the same. Each death shatters, so up to
171 bits fly at once. A step with 44 bits in the air took 0.19 ms in Node, against
0.10 ms with none.
