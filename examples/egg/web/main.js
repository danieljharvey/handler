// The page: it reads the keys, and draws the last frame the game sent, the
// way the original draws it. The board goes on a canvas of its own, a tile
// 64 pixels wide, and that canvas is turned by the frame's angle and scaled
// onto the screen. Each egg is turned back the other way, so it stays upright.
const TILE = 64;
const KEY = 0;

const screen = document.getElementById('screen');
const status = document.getElementById('status');
const board = document.createElement('canvas');

// What the game calls each key: 3 and 4 turn the board left and right.
const shared = new SharedArrayBuffer(8);
const keys = new Int32Array(shared);
const press = (code) => Atomics.store(keys, KEY, code);

document.addEventListener('keydown', (event) => {
  const code = { ArrowLeft: 3, a: 3, ArrowRight: 4, d: 4 }[event.key];
  if (code) {
    event.preventDefault();
    press(code);
  }
});
document.getElementById('left').addEventListener('click', () => press(3));
document.getElementById('right').addEventListener('click', () => press(4));

// Each picture is loaded the first time a frame names it, and is drawn from
// the next frame after it arrives.
const images = new Map();
function image(path) {
  let img = images.get(path);
  if (!img) {
    img = new Image();
    img.src = path.replace(/^\//, '');
    images.set(path, img);
  }
  return img.complete && img.naturalWidth > 0 ? img : null;
}

function fitScreen() {
  const side = Math.max(64, Math.min(window.innerWidth, window.innerHeight - 48) - 16);
  const ratio = window.devicePixelRatio || 1;
  screen.style.width = screen.style.height = `${side}px`;
  screen.width = screen.height = Math.round(side * ratio);
}
window.addEventListener('resize', fitScreen);
fitScreen();

function drawBoard({ squares, sprites, info }) {
  board.width = info.width * TILE;
  board.height = info.height * TILE;
  const context = board.getContext('2d');
  for (const { x, y, img } of squares) {
    const picture = image(img);
    if (picture) context.drawImage(picture, x * TILE, y * TILE);
  }
  const turn = (info.angle * Math.PI) / 180;
  for (const { x, y, img, frame } of sprites) {
    const picture = image(img);
    if (!picture) continue;
    // A picture one tile wide has one frame.
    const along = picture.naturalWidth > TILE ? frame * TILE : 0;
    context.save();
    context.translate(x + TILE / 2, y + TILE / 2);
    context.rotate(-turn);
    context.drawImage(picture, along, 0, TILE, TILE, -TILE / 2, -TILE / 2, TILE, TILE);
    context.restore();
  }
}

// The original's background, a gradient behind the board.
function drawScreen(angle) {
  const context = screen.getContext('2d');
  const side = screen.width;
  const gradient = context.createLinearGradient(side / 2, 0, side / 2, side);
  gradient.addColorStop(0, '#dd8888');
  gradient.addColorStop(0.6, '#192b34');
  gradient.addColorStop(0.8, '#102029');
  gradient.addColorStop(1, '#152b26');
  context.fillStyle = gradient;
  context.fillRect(0, 0, side, side);
  context.save();
  context.translate(side / 2, side / 2);
  context.rotate((angle * Math.PI) / 180);
  context.drawImage(board, -side / 2, -side / 2, side, side);
  context.restore();
}

let latest = null;
function paint() {
  if (latest) {
    drawBoard(latest);
    drawScreen(latest.info.angle);
    status.textContent = `Level ${latest.info.level} · Score ${latest.info.score}`;
    latest = null;
  }
  requestAnimationFrame(paint);
}

if (!crossOriginIsolated) {
  status.textContent = 'Serve this page with web/serve.mjs';
} else {
  const worker = new Worker('worker.js', { type: 'module' });
  worker.onmessage = ({ data }) => {
    if ('frame' in data) latest = data.frame;
    if ('score' in data) {
      latest = null;
      status.textContent = `The end · Score ${data.score}`;
    }
  };
  worker.onerror = (event) => {
    status.textContent = 'The game stopped';
    console.error(event.message);
  };
  worker.postMessage({ shared });
  requestAnimationFrame(paint);
}
