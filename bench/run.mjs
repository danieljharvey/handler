// Run every program in bench/programs at three sizes, and check every answer.
//
//   node bench/run.mjs <compiler> [--engine v8|wasmtime] [--only name,name]
//                                 [--save file] [--against file]
//
// The three sizes of one program say how its cost grows. Each size is four
// times the one before, or for fib four more, so a linear program costs
// about four times as much at each step and a quadratic one about sixteen.
//
// Under v8 the module runs in this process and only the call to `run` is
// timed. Run node with --no-liftoff, as the justfile does: a program here is
// one long call, and how much of it runs before V8 has optimised its
// functions depends on things that have nothing to do with the code, such as
// how big the module is. A change to the string helpers once made a program
// that has no strings 1.4x slower without it, and the same with it. Under wasmtime it runs as a separate process from a module compiled
// ahead of time, so the time includes the start of wasmtime itself, which is
// about 10ms. The best of five runs is kept, because noise only ever adds.
//
// A wrong answer is a failure, not a slow result. So is a trap.

import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { WASI } from 'node:wasi';

const programs = new URL('programs/', import.meta.url);

const fib = (n) => (n < 2 ? n : fib(n - 1) + fib(n - 2));
// What f gives for each of 1 to n, added up.
const sum = (n, f) => { let total = 0; for (let i = 1; i <= n; i++) total += f(i); return total; };
// grid.hnd, step by step.
const grid = (n) => {
  const width = 16;
  const board = new Array(width * width).fill(0);
  const cell = (x, y) => (x < 0 || y < 0 || x >= width || y >= width ? 0 : board[y * width + x]);
  let acc = 0;
  for (let i = n; i > 0; i--) {
    const x = i % width;
    const y = Math.floor(i / width) % width;
    acc += cell(x - 1, y) + cell(x + 1, y) + cell(x, y - 1) + cell(x, y + 1);
    board[y * width + x] = 1;
  }
  return acc;
};
// search.hnd's search: the first i below 50 whose square is target, or 0.
const search = (target) => { for (let i = 0; i < 50; i++) if ((i * i) % 101 === target) return i; return 0; };
const i32 = (n) => Number(BigInt.asIntN(32, BigInt(n)));

// The sizes, and what the answer has to be at each one.
const cases = {
  loop: { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => n },
  fib: { sizes: [20, 24, 28], answer: fib },
  'recurse-deep': { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  list: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => i32((n * (n + 1)) / 2) },
  'perform-shallow': { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  state: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  'state-held': { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  'perform-deep': { sizes: [1_000, 4_000, 16_000], answer: (n) => n },
  'string-drop': { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  join: { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => 2 * n - 5 },
  // One program for each optimisation still to do, so it has something to
  // show. Each is written so that what it targets dominates.
  closures: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => n },
  'higher-order': { sizes: [2_500, 10_000, 40_000], answer: (n) => n },
  'small-functions': { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => n },
  'float-in': { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => n },
  generic: { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => n },
  'record-return': { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => 3 * n },
  cse: { sizes: [625_000, 2_500_000, 10_000_000], answer: (n) => n },
  // Programs like real ones, where no one thing dominates, so a change
  // tuned to the programs above is checked against code it was not
  // written for.
  interpreter: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => sum(n, (i) => ((4 * (i % 10) + 3) % 7)) },
  sort: { sizes: [10_000, 40_000, 160_000], answer: (n) => n },
  strings: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => sum(n, (i) => String(i).length + String(i * 3).length) },
  grid: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => grid(n) },
  search: { sizes: [62_500, 250_000, 1_000_000], answer: (n) => sum(n, (i) => search(i % 101) % 2) },
};

const args = process.argv.slice(2);
const option = (name) => {
  const at = args.indexOf(name);
  return at < 0 ? undefined : args.splice(at, 2)[1];
};
const engine = option('--engine') ?? 'v8';
const only = option('--only')?.split(',');
const save = option('--save');
const against = option('--against');
const [compiler] = args;
if (!compiler || !['v8', 'wasmtime'].includes(engine)) {
  console.error('usage: node bench/run.mjs <compiler> [--engine v8|wasmtime] [--only a,b] [--save f] [--against f]');
  process.exit(2);
}

const known = readdirSync(programs).filter((f) => f.endsWith('.hnd')).map((f) => basename(f, '.hnd'));
for (const name of known) if (!cases[name]) throw new Error(`bench/programs/${name}.hnd has no entry in cases`);

const work = mkdtempSync(join(tmpdir(), 'handler-bench-'));
const before = against ? JSON.parse(readFileSync(against, 'utf8')) : {};
const results = {};
let failed = false;

const timeV8 = async (wasm) => {
  const module = await WebAssembly.compile(readFileSync(wasm));
  let best = Infinity;
  let answer;
  for (let i = 0; i < 5; i++) {
    const wasi = new WASI({ version: 'preview1' });
    const instance = await WebAssembly.instantiate(module, { wasi_snapshot_preview1: wasi.getImportObject().wasi_snapshot_preview1 });
    const start = performance.now();
    answer = instance.exports.run();
    best = Math.min(best, performance.now() - start);
  }
  return { ms: best, answer };
};

const timeWasmtime = (wasm) => {
  const cwasm = wasm.replace(/\.wasm$/, '.cwasm');
  execFileSync('wasmtime', ['compile', wasm, '-o', cwasm]);
  let best = Infinity;
  let answer;
  for (let i = 0; i < 5; i++) {
    const start = performance.now();
    const run = spawnSync('wasmtime', ['run', '--allow-precompiled', '--invoke', 'run', cwasm], { encoding: 'utf8' });
    const ms = performance.now() - start;
    if (run.status !== 0) throw new Error(run.stderr.split('\n').find((l) => /trap|error/i.test(l)) ?? run.stderr);
    answer = Number(run.stdout.trim().split('\n').at(-1));
    best = Math.min(best, ms);
  }
  return { ms: best, answer };
};

for (const name of only ?? known) {
  const source = readFileSync(new URL(`${name}.hnd`, programs), 'utf8');
  for (const n of cases[name].sizes) {
    const key = `${name} ${n}`;
    const stem = join(work, `${name}-${n}`);
    writeFileSync(`${stem}.hnd`, source.replaceAll('{{N}}', String(n)));
    writeFileSync(`${stem}.wat`, execFileSync(compiler, [`${stem}.hnd`], { maxBuffer: 1 << 28 }));
    execFileSync('wasm-tools', ['parse', `${stem}.wat`, '-o', `${stem}.wasm`]);
    let line;
    try {
      const { ms, answer } = await (engine === 'v8' ? timeV8 : timeWasmtime)(`${stem}.wasm`);
      const expected = cases[name].answer(n);
      if (answer !== expected) {
        failed = true;
        line = `WRONG: answered ${answer}, expected ${expected}`;
      } else {
        results[key] = ms;
        const ratio = before[key] ? `  ${(ms / before[key]).toFixed(2)}x of before` : '';
        line = `${ms.toFixed(1).padStart(9)} ms${ratio}`;
      }
    } catch (error) {
      failed = true;
      line = `FAIL: ${error.message.split('\n')[0]}`;
    }
    console.log(`${name.padEnd(16)} N=${String(n).padEnd(10)} ${line}`);
  }
}

if (save) writeFileSync(save, JSON.stringify(results, null, 2) + '\n');
process.exit(failed ? 1 : 0);
