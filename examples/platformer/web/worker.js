// Runs the game. The game is a component that jco has turned into
// JavaScript, served at game/. Its imports are synchronous and run() does not
// return, so it runs here and not on the page.
//
// frame goes straight to the page. held reads the keys from shared memory,
// where the page puts them: left and right are held, and a jump, a switch or
// a click is taken, so one press is one jump. The view's size and where the
// last click was are there too. jco names a WIT field in JavaScript's way, so
// press-x is pressX. sleep waits on that memory with Atomics.wait,
// until a time ms after the last one it woke at, so the time the game spends
// between two sleeps does not make the game slower.
//
// The editor's files go through the page, which has the storage and the
// file picker. save sends the level to it as the original's JSON, and pick
// asks it for a file. The page puts the file's text in a second piece of
// shared memory, and says so in the keys, since this worker sleeps in
// Atomics.wait and never hears a message after the start. picked reads it as
// a level.
import { fromJson, toJson } from './level-json.js';

const LEFT = 0;
const RIGHT = 1;
const JUMP = 2;
const SWITCH = 3;
const PRESS = 4;
const PRESS_X = 5;
const PRESS_Y = 6;
const VIEW_W = 7;
const VIEW_H = 8;
const UP = 9;
const DOWN = 10;
const ENTER = 11;
const SPACE = 12;
const ESCAPE = 13;
const DIGIT = 14;
const LETTER = 15;
const DRAG = 16;
const LOADED = 17;
const NEVER = 31;
// Eight fingers from slot 32, eight words each: whether the slot is in use,
// the finger's id, where it landed and where it is, whether it came off (1
// lifted, 2 cancelled), and whether the game has seen it.
const [FINGERS, FINGER_SLOTS, FINGER_WORDS] = [32, 8, 8];

self.onmessage = async ({ data: { shared, file } }) => {
  const keys = new Int32Array(shared);
  const text = new Uint8Array(file);
  let waiting;
  const { instantiate } = await import('./game/component.js');
  let wake = 0;
  const game = await instantiate((path) => WebAssembly.compileStreaming(fetch(`game/${path}`)), {
    'handler:program/canvas': {
      // Each frame says when its step ran, on the clock the page shares, so
      // the page can draw between two steps at the moment the screen asks.
      frame: (frame) => self.postMessage({ frame, at: performance.timeOrigin + performance.now() }),
    },
    'handler:program/keys': {
      held: () => ({
        left: Atomics.load(keys, LEFT) === 1,
        right: Atomics.load(keys, RIGHT) === 1,
        jump: Atomics.exchange(keys, JUMP, 0) === 1,
        switch: Atomics.exchange(keys, SWITCH, 0) === 1,
        press: Atomics.exchange(keys, PRESS, 0) === 1,
        pressX: Atomics.load(keys, PRESS_X),
        pressY: Atomics.load(keys, PRESS_Y),
        viewW: Atomics.load(keys, VIEW_W),
        viewH: Atomics.load(keys, VIEW_H),
        up: Atomics.exchange(keys, UP, 0) === 1,
        down: Atomics.exchange(keys, DOWN, 0) === 1,
        enter: Atomics.exchange(keys, ENTER, 0) === 1,
        space: Atomics.exchange(keys, SPACE, 0) === 1,
        escape: Atomics.exchange(keys, ESCAPE, 0) === 1,
        digit: Atomics.exchange(keys, DIGIT, -1),
        letter: String.fromCharCode(Atomics.exchange(keys, LETTER, 0)).replace('\0', ''),
        drag: Atomics.load(keys, DRAG) === 1,
        loaded: read(),
        touches: fingers(),
      }),
    },
    'handler:program/files': {
      save: (level) => self.postMessage({ save: toJson(level) }),
      pick: () => self.postMessage({ pick: true }),
      picked: () => {
        const level = waiting && fromJson(waiting);
        waiting = undefined;
        return level;
      },
    },
    'handler:program/clock': {
      sleep: (ms) => {
        const now = performance.now();
        wake = Math.max(wake + ms, now);
        Atomics.wait(keys, NEVER, 0, wake - now);
      },
    },
  });
  // Every finger in a slot, once each as fresh. One that came off is handed
  // over once more, and its slot is free again.
  function fingers() {
    const out = [];
    for (let i = 0; i < FINGER_SLOTS; i++) {
      const at = FINGERS + i * FINGER_WORDS;
      if (Atomics.load(keys, at) !== 1) continue;
      const ended = Atomics.load(keys, at + 6);
      out.push({
        id: Atomics.load(keys, at + 1),
        ox: Atomics.load(keys, at + 2),
        oy: Atomics.load(keys, at + 3),
        x: Atomics.load(keys, at + 4),
        y: Atomics.load(keys, at + 5),
        fresh: Atomics.exchange(keys, at + 7, 1) === 0,
        down: ended === 0,
        lifted: ended === 1,
      });
      if (ended !== 0) Atomics.store(keys, at, 0);
    }
    return out;
  }

  // The page writes the length of a file's text to LOADED once the text is
  // in place.
  function read() {
    const length = Atomics.exchange(keys, LOADED, 0);
    if (length === 0) return false;
    waiting = new TextDecoder().decode(text.slice(0, length));
    return true;
  }
  game.run();
};
