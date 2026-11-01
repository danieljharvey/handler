// Serves the browser version of the platformer:
//
//   node examples/platformer/web/serve.mjs <the folder jco wrote> [port]
//
// The page and its pictures come from this folder, and the game from the
// folder jco wrote, at game/. A picture this folder does not have comes from
// the egg's, since most of the art is the egg's. The game runs in a worker that waits on shared
// memory, and a browser only gives a page shared memory when it is
// cross-origin isolated, which is what the two headers below ask for.
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = fileURLToPath(new URL('.', import.meta.url));
const egg = fileURLToPath(new URL('../../egg/web/', import.meta.url));
const game = process.argv[2];
const port = Number(process.argv[3] ?? 8080);
if (!game) {
  console.error('usage: node serve.mjs <the folder jco wrote> [port]');
  process.exit(1);
}

const types = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.wasm': 'application/wasm',
  '.png': 'image/png',
};

// A path inside root, or nothing if the request walks out of it.
function inside(root, path) {
  const full = normalize(join(root, path));
  return full.startsWith(normalize(root + sep)) ? full : null;
}

createServer(async (request, response) => {
  const path = decodeURIComponent(new URL(request.url, 'http://here').pathname);
  const file = path === '/' ? join(here, 'index.html')
    : path.startsWith('/game/') ? inside(game, path.slice('/game/'.length))
    : inside(here, path.slice(1));
  try {
    if (!file) throw new Error('outside');
    const fallback = path.startsWith('/img/') ? inside(egg, path.slice(1)) : null;
    const body = await readFile(file).catch((error) => {
      if (fallback) return readFile(fallback);
      throw error;
    });
    response.writeHead(200, {
      'Content-Type': types[extname(file)] ?? 'application/octet-stream',
      'Cross-Origin-Opener-Policy': 'same-origin',
      'Cross-Origin-Embedder-Policy': 'require-corp',
    });
    response.end(body);
  } catch {
    response.writeHead(404).end('not found');
  }
}).listen(port, () => console.log(`Platformer: http://localhost:${port}/`));
