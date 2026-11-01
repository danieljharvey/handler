// The page: it reads the keys, and draws the last frame the game sent.
//
// A cell is 32 pixels, and the board is drawn at whatever scale fits the
// window. The board is a torus, so an egg over an edge is drawn on the far
// side as well, and the two halves meet.
const CELL = 32;
const FRAME = 64;
const [LEFT, RIGHT, JUMP, SWITCH] = [0, 1, 2, 3];
const YELLOW = '#ffd23f';

const screen = document.getElementById('screen');
const status = document.getElementById('status');

const shared = new SharedArrayBuffer(20);
const keys = new Int32Array(shared);

const held = { ArrowLeft: LEFT, a: LEFT, ArrowRight: RIGHT, d: RIGHT };
const jumps = new Set(['ArrowUp', 'w', ' ']);
document.addEventListener('keydown', (event) => {
  if (event.key in held) Atomics.store(keys, held[event.key], 1);
  else if (jumps.has(event.key) && !event.repeat) Atomics.store(keys, JUMP, 1);
  else if (event.key === 'Tab' && !event.repeat) Atomics.store(keys, SWITCH, 1);
  else return;
  event.preventDefault();
});
document.addEventListener('keyup', (event) => {
  if (event.key in held) Atomics.store(keys, held[event.key], 0);
});

// Each picture is loaded the first time a frame names it, and is drawn from
// the next frame after it arrives.
const images = new Map();
function image(path) {
  let img = images.get(path);
  if (!img) {
    img = new Image();
    img.src = path;
    images.set(path, img);
  }
  return img.complete && img.naturalWidth > 0 ? img : null;
}

// The night dims and cools everything in the world, the way NIGHT_DIM does.
const NIGHT = 'saturate(0.5) brightness(0.68)';

function draw({ squares, sprites, width, height, name, score, night, hurt, won }) {
  status.textContent = `${name} · Score ${score}`;
  const dim = (tint) => [night ? NIGHT : '', tint].join(' ').trim() || 'none';
  const ratio = window.devicePixelRatio || 1;
  const scale = Math.min(window.innerWidth / (width * CELL), (window.innerHeight - 40) / (height * CELL));
  screen.style.width = `${width * CELL * scale}px`;
  screen.style.height = `${height * CELL * scale}px`;
  screen.width = Math.round(width * CELL * scale * ratio);
  screen.height = Math.round(height * CELL * scale * ratio);
  const context = screen.getContext('2d');
  context.setTransform(scale * ratio, 0, 0, scale * ratio, 0, 0);
  context.fillStyle = night ? '#24325a' : '#9fd3f0';
  context.fillRect(0, 0, width * CELL, height * CELL);

  for (const { x, y, img, turn, tint } of squares) {
    const picture = image(img);
    if (!picture) continue;
    context.save();
    context.filter = dim(tint);
    context.translate(x * CELL + CELL / 2, y * CELL + CELL / 2);
    context.rotate((turn * Math.PI) / 2);
    // A sprite sheet's first frame stands for the whole sheet.
    context.drawImage(picture, 0, 0, Math.min(picture.naturalWidth, FRAME), picture.naturalHeight, -CELL / 2, -CELL / 2, CELL, CELL);
    context.restore();
  }

  const [fieldWidth, fieldHeight] = [width * CELL, height * CELL];
  for (const { x, y, img, frame, facing, tint, active, layers } of sprites) {
    const picture = image(img);
    if (!picture) continue;
    // An egg is 28 pixels in a 32 pixel cell, and its picture fills the cell.
    const shifts = (at, span) => [0, at + CELL > span ? -span : at < 0 ? span : null].filter((s) => s !== null);
    for (const dx of shifts(x - 2, fieldWidth)) {
      for (const dy of shifts(y - 4, fieldHeight)) {
        context.save();
        context.filter = dim(tint);
        // An egg the player is not moving is drawn faint.
        context.globalAlpha = active ? 1 : 0.6;
        context.translate(x - 2 + dx + CELL / 2, y - 4 + dy + CELL / 2);
        context.scale(facing < 0 ? -1 : 1, 1);
        context.drawImage(picture, frame * FRAME, 0, FRAME, FRAME, -CELL / 2, -CELL / 2, CELL, CELL);
        context.restore();
        // One ring for each egg nested inside, and an arrow over the egg the
        // player moves.
        const [cx, cy] = [x + dx + 14, y + dy + 14];
        context.strokeStyle = YELLOW;
        context.lineWidth = 1.5;
        for (let k = 1; k <= layers; k++) {
          context.beginPath();
          context.arc(cx, cy, 16 + k * 3, 0, Math.PI * 2);
          context.stroke();
        }
        if (active) {
          context.fillStyle = YELLOW;
          context.beginPath();
          context.moveTo(cx - 6, cy - 32);
          context.lineTo(cx + 6, cy - 32);
          context.lineTo(cx, cy - 22);
          context.fill();
        }
      }
    }
  }

  // A cool cast over the night, a red flash after a death, and a word for a
  // won level.
  const overlay = (colour) => {
    context.fillStyle = colour;
    context.fillRect(0, 0, fieldWidth, fieldHeight);
  };
  if (night) overlay('rgba(40, 60, 140, 0.25)');
  if (hurt) overlay('rgba(220, 30, 30, 0.3)');
  if (won) {
    overlay('rgba(0, 0, 0, 0.35)');
    context.fillStyle = '#ffd23f';
    context.font = 'bold 48px system-ui, sans-serif';
    context.textAlign = 'center';
    context.textBaseline = 'middle';
    context.fillText('Well done', fieldWidth / 2, fieldHeight / 2);
  }
}

let latest = null;
function paint() {
  if (latest) {
    draw(latest);
    latest = null;
  }
  requestAnimationFrame(paint);
}

if (!crossOriginIsolated) {
  status.textContent = 'Serve this page with web/serve.mjs';
} else {
  status.textContent = 'Loading';
  const worker = new Worker('worker.js', { type: 'module' });
  worker.onmessage = ({ data }) => {
    if ('frame' in data) latest = data.frame;
  };
  worker.onerror = (event) => {
    status.textContent = 'The game stopped';
    console.error(event.message);
  };
  worker.postMessage({ shared });
  requestAnimationFrame(paint);
}
