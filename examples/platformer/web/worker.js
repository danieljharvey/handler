// Runs the game. The game is a component that jco has turned into
// JavaScript, served at game/. Its imports are synchronous and run() does not
// return, so it runs here and not on the page.
//
// frame goes straight to the page. held reads the keys from shared memory,
// where the page puts them: left and right are held, and a jump or a switch
// is taken, so one press is one jump. sleep waits on that memory with Atomics.wait,
// until a time ms after the last one it woke at, so the time the game spends
// between two sleeps does not make the game slower.
const LEFT = 0;
const RIGHT = 1;
const JUMP = 2;
const SWITCH = 3;
const NEVER = 4;

self.onmessage = async ({ data: { shared } }) => {
  const keys = new Int32Array(shared);
  const { instantiate } = await import('./game/component.js');
  let wake = 0;
  const game = await instantiate((path) => WebAssembly.compileStreaming(fetch(`game/${path}`)), {
    'handler:program/canvas': {
      frame: (frame) => self.postMessage({ frame }),
    },
    'handler:program/keys': {
      held: () => ({
        left: Atomics.load(keys, LEFT) === 1,
        right: Atomics.load(keys, RIGHT) === 1,
        jump: Atomics.exchange(keys, JUMP, 0) === 1,
        switch: Atomics.exchange(keys, SWITCH, 0) === 1,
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
