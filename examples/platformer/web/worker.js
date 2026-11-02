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
const LEFT = 0;
const RIGHT = 1;
const JUMP = 2;
const SWITCH = 3;
const PRESS = 4;
const PRESS_X = 5;
const PRESS_Y = 6;
const VIEW_W = 7;
const VIEW_H = 8;
const NEVER = 9;

self.onmessage = async ({ data: { shared } }) => {
  const keys = new Int32Array(shared);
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
      }),
    },
    'handler:program/clock': {
      sleep: (ms) => {
        const now = performance.now();
        wake = Math.max(wake + ms, now);
        Atomics.wait(keys, NEVER, 0, wake - now);
      },
    },
  });
  game.run();
};
