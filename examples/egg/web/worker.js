// Runs the game. The game is a component that jco has turned into
// JavaScript, served at game/. Its imports are synchronous and run() does not
// return until the game ends, so it runs here and not on the page.
//
// frame is a whole frame, its tiles and sprites as two lists, and it goes
// straight to the page. key takes the last key from shared memory, where the
// page puts it. sleep waits on that
// memory with Atomics.wait, which only the time running out ends. It waits
// until a time ms after the last one it woke at, so the time the game spends
// between two sleeps does not make the game slower.
const KEY = 0;
const NEVER = 1;

self.onmessage = async ({ data: { shared } }) => {
  const keys = new Int32Array(shared);
  const { instantiate } = await import('./game/component.js');
  let wake = 0;
  const game = await instantiate((path) => WebAssembly.compileStreaming(fetch(`game/${path}`)), {
    'handler:program/canvas': {
      frame: ({ squares, sprites, ...info }) => {
        self.postMessage({ frame: { squares, sprites, info } });
      },
    },
    'handler:program/keys': { key: () => Atomics.exchange(keys, KEY, 0) },
    'handler:program/clock': {
      sleep: (ms) => {
        const now = performance.now();
        wake = Math.max(wake + ms, now);
        Atomics.wait(keys, NEVER, 0, wake - now);
      },
    },
  });
  self.postMessage({ score: game.run() });
};
