// Plays a game in a terminal: snake, or the egg. The game is a component that
// jco has turned into JavaScript, and this is its host:
//
//   node examples/terminal-host.mjs <the folder jco wrote>
//
// It offers every effect either game imports: draw, key, sleep and roll. A
// game that imports fewer is given what it needs and ignores the rest.
//
// A component's imports are synchronous, and the game does not return until it
// ends, so it runs in a worker. This thread reads the keyboard and keeps the
// last key in shared memory, where key() takes it. sleep() waits on that memory
// with Atomics.wait, which only the time running out ends. It waits until a
// time ms after the last one it woke at, so the time the game spends between
// two sleeps does not make the game slower.
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// Where the last key is, and a place nothing ever writes, to wait on.
const KEY = 0;
const NEVER = 1;

// What the game calls each key: 1 to 4 are up, down, left and right, and 5 is
// quit. Arrows and WASD both steer.
function keyCode(text) {
  switch (text) {
    case '\x1b[A': case 'w': return 1;
    case '\x1b[B': case 's': return 2;
    case '\x1b[D': case 'a': return 3;
    case '\x1b[C': case 'd': return 4;
    case 'q': case '\x03': return 5;
    default: return 0;
  }
}

if (isMainThread) {
  const shared = new Int32Array(new SharedArrayBuffer(8));
  const worker = new Worker(new URL(import.meta.url), { workerData: { dir: process.argv[2], shared } });
  const terminal = process.stdin.isTTY;
  const restore = () => {
    process.stdout.write('\x1b[?25h');
    if (terminal) process.stdin.setRawMode(false);
  };
  process.stdout.write('\x1b[?25l');
  if (terminal) process.stdin.setRawMode(true);
  process.stdin.on('data', (bytes) => {
    const code = keyCode(bytes.toString());
    if (code) Atomics.store(shared, KEY, code);
  });
  worker.on('message', (message) => {
    if ('frame' in message) process.stdout.write('\x1b[H\x1b[2J' + message.frame + '\n');
    if ('score' in message) {
      restore();
      process.stdout.write(`final score ${message.score}\n`);
      process.exit(0);
    }
  });
  worker.on('error', (error) => {
    restore();
    console.error(error);
    process.exit(1);
  });
} else {
  const { dir, shared } = workerData;
  let wake = 0;
  const { instantiate } = await import(pathToFileURL(join(dir, 'component.js')).href);
  const game = instantiate((path) => new WebAssembly.Module(readFileSync(join(dir, path))), {
    'handler:program/screen': { draw: (frame) => parentPort.postMessage({ frame }) },
    'handler:program/keys': { key: () => Atomics.exchange(shared, KEY, 0) },
    'handler:program/clock': {
      sleep: (ms) => {
        const now = performance.now();
        wake = Math.max(wake + ms, now);
        Atomics.wait(shared, NEVER, 0, wake - now);
      },
    },
    'handler:program/dice': { roll: (n) => Math.floor(Math.random() * n) },
  });
  parentPort.postMessage({ score: game.run() });
}
