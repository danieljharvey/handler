// The page: it reads the keys, and draws the last frame the game sent.
//
// The camera holds the point the game says at the middle of the window,
// twice the size. The board is a torus, so the space past an edge shows the
// far side of the board: only the cells in view are drawn, each looked up
// wrapped, and each egg is drawn at every copy of it the window can show.
const CELL = 32;
const FRAME = 64;
const ZOOM = 2;
const [LEFT, RIGHT, JUMP, SWITCH, PRESS, PRESS_X, PRESS_Y, VIEW_W, VIEW_H] = [0, 1, 2, 3, 4, 5, 6, 7, 8];
const BADGE_R = 17;
const YELLOW = '#ffd23f';

const screen = document.getElementById('screen');
const status = document.getElementById('status');

const shared = new SharedArrayBuffer(40);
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

// A click on an egg, or on a badge, takes that egg. The game decides which,
// from where the click was in the view.
screen.addEventListener('mousedown', (event) => {
  const box = screen.getBoundingClientRect();
  Atomics.store(keys, PRESS_X, Math.round(event.clientX - box.left));
  Atomics.store(keys, PRESS_Y, Math.round(event.clientY - box.top));
  Atomics.store(keys, PRESS, 1);
});

// The view's size, for the game to place badges and find a click in.
function view() {
  const size = [window.innerWidth, window.innerHeight - 40];
  Atomics.store(keys, VIEW_W, size[0]);
  Atomics.store(keys, VIEW_H, size[1]);
  return size;
}
view();
window.addEventListener('resize', view);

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

// A picture recoloured by a CSS filter, made once and drawn from then on. A
// canvas filter costs a pass on every draw, and the night puts one on
// everything, so the original keeps a copy for each filter too: see
// canvas.rs.
const tinted = new Map();
function picture(path, filter) {
  const img = image(path);
  if (!img || filter === 'none') return img;
  const key = `${path}|${filter}`;
  let copy = tinted.get(key);
  if (!copy) {
    copy = document.createElement('canvas');
    copy.width = img.naturalWidth;
    copy.height = img.naturalHeight;
    const context = copy.getContext('2d');
    context.filter = filter;
    context.drawImage(img, 0, 0);
    tinted.set(key, copy);
  }
  return copy;
}

// The canvas is the window's size, and only changes when the window does:
// setting its size clears it and makes it again.
function fit(w, h, ratio) {
  const [width, height] = [Math.round(w * ratio), Math.round(h * ratio)];
  if (screen.width !== width || screen.height !== height) {
    screen.style.width = `${w}px`;
    screen.style.height = `${h}px`;
    screen.width = width;
    screen.height = height;
  }
}

// The night dims and cools everything in the world, the way NIGHT_DIM does.
const NIGHT = 'saturate(0.5) brightness(0.68)';

// The original's skies, top to bottom: a sunset, and a cold night.
const SKIES = {
  day: [[0, '#241a3a'], [0.55, '#6b3a63'], [0.8, '#c95f43'], [1, '#f4a15c']],
  night: [[0, '#04050d'], [0.5, '#0d1430'], [0.8, '#1b2a55'], [1, '#33447a']],
};

function draw(frame) {
  // jco gives a WIT field its JavaScript name: cam-x is camX.
  const { squares, sprites, blades, badges, width, height, camX: cam_x, camY: cam_y, angle, name, score, night, hurt, won } = frame;
  status.textContent = `${name} · Score ${score}`;
  const dim = (tint) => [night ? NIGHT : '', tint].join(' ').trim() || 'none';

  const ratio = window.devicePixelRatio || 1;
  const [w, h] = view();
  fit(w, h, ratio);
  const context = screen.getContext('2d');
  context.setTransform(ratio, 0, 0, ratio, 0, 0);

  const sky = context.createLinearGradient(0, 0, 0, h);
  for (const [at, colour] of SKIES[night ? 'night' : 'day']) sky.addColorStop(at, colour);
  context.fillStyle = sky;
  context.fillRect(0, 0, w, h);

  // The world, in board pixels, with the camera at the middle and the board
  // turned about it by the angle, which is in hundredths of a degree.
  context.save();
  context.translate(w / 2, h / 2);
  context.rotate((angle / 100) * (Math.PI / 180));
  context.scale(ZOOM, ZOOM);
  context.translate(-cam_x, -cam_y);

  const [fieldWidth, fieldHeight] = [width * CELL, height * CELL];
  const cells = new Map(squares.map((s) => [s.y * width + s.x, s]));
  // A turned view reaches as far as its corners, whichever way it is turned.
  const corner = Math.hypot(w, h) / 2 / ZOOM + CELL;
  const reach = [corner, corner];
  const [x0, x1] = [Math.floor((cam_x - reach[0]) / CELL), Math.floor((cam_x + reach[0]) / CELL)];
  const [y0, y1] = [Math.floor((cam_y - reach[1]) / CELL), Math.floor((cam_y + reach[1]) / CELL)];
  const wrap = (n, span) => ((n % span) + span) % span;
  for (let gx = x0; gx <= x1; gx++) {
    for (let gy = y0; gy <= y1; gy++) {
      const square = cells.get(wrap(gy, height) * width + wrap(gx, width));
      const art = square && picture(square.img, dim(square.tint));
      if (!art) continue;
      context.save();
      context.translate(gx * CELL + CELL / 2, gy * CELL + CELL / 2);
      context.rotate((square.turn * Math.PI) / 2);
      // A sprite sheet's first frame stands for the whole sheet.
      context.drawImage(art, 0, 0, Math.min(art.width, FRAME), art.height, -CELL / 2, -CELL / 2, CELL, CELL);
      context.restore();
    }
  }

  // Every copy of an egg that lands in view: a lap of the board each way, as
  // far as the window reaches.
  const laps = (at, centre, span, half) => {
    const out = [];
    const first = Math.ceil((centre - half - CELL - at) / span);
    const last = Math.floor((centre + half + CELL - at) / span);
    for (let k = first; k <= last; k++) out.push(at + k * span);
    return out;
  };
  // Blades first, then eggs, as the original draws them. A blade is never
  // faint: only an egg the player is not moving is.
  const drawn = [...blades.map((b) => ({ ...b, blade: true })), ...sprites];
  for (const { x, y, img, frame: picture_frame, facing, tint, active, layers, turn, blade } of drawn) {
    const art = picture(img, dim(tint));
    if (!art) continue;
    for (const ex of laps(x, cam_x, fieldWidth, reach[0])) {
      for (const ey of laps(y, cam_y, fieldHeight, reach[1])) {
        context.save();
        // An egg the player is not moving is drawn faint. Every picture is a
        // cell square, centred on what it shows.
        context.globalAlpha = active || blade ? 1 : 0.6;
        context.translate(ex, ey);
        context.rotate((turn / 100) * (Math.PI / 180));
        context.scale(facing < 0 ? -1 : 1, 1);
        context.drawImage(art, picture_frame * FRAME, 0, FRAME, FRAME, -CELL / 2, -CELL / 2, CELL, CELL);
        context.restore();
        // One ring for each egg nested inside, and an arrow over the egg the
        // player moves.
        const [cx, cy] = [ex, ey];
        context.strokeStyle = YELLOW;
        context.lineWidth = 1.5;
        for (let k = 1; k <= layers; k++) {
          context.beginPath();
          context.arc(cx, cy, 16 + k * 3, 0, Math.PI * 2);
          context.stroke();
        }
        // The arrow is drawn up the screen, so it turns with the egg.
        if (active) {
          context.save();
          context.translate(cx, cy);
          context.rotate((turn / 100) * (Math.PI / 180));
          context.fillStyle = YELLOW;
          context.beginPath();
          context.moveTo(-6, -32);
          context.lineTo(6, -32);
          context.lineTo(0, -22);
          context.fill();
          context.restore();
        }
      }
    }
  }
  context.restore();

  // A badge for every egg that may be taken and the view cannot show, on the
  // edge nearest it. A cold ring marks an egg in the other layer.
  for (const { x, y, img, tint, elsewhere } of badges) {
    context.fillStyle = 'rgba(14, 14, 18, 0.72)';
    context.beginPath();
    context.arc(x, y, BADGE_R, 0, Math.PI * 2);
    context.fill();
    const art = picture(img, dim(tint));
    if (art) {
      const size = BADGE_R * 1.5;
      context.drawImage(art, 0, 0, FRAME, FRAME, x - size / 2, y - size / 2, size, size);
    }
    context.strokeStyle = elsewhere ? '#7fb2ff' : YELLOW;
    context.lineWidth = 2;
    context.beginPath();
    context.arc(x, y, BADGE_R, 0, Math.PI * 2);
    context.stroke();
  }

  // A cool cast over the night, a red flash after a death, and a word for a
  // won level, over the whole window.
  const overlay = (colour) => {
    context.fillStyle = colour;
    context.fillRect(0, 0, w, h);
  };
  if (night) overlay('rgba(42, 76, 156, 0.16)');
  if (hurt) overlay('rgba(192, 57, 43, 0.35)');
  if (won) {
    overlay('rgba(0, 0, 0, 0.35)');
    context.fillStyle = YELLOW;
    context.font = 'bold 48px system-ui, sans-serif';
    context.textAlign = 'center';
    context.textBaseline = 'middle';
    context.fillText('Well done', w / 2, h / 2);
  }
}

// The game steps sixty times a second, on its own clock, and the screen
// asks for a picture on its own, perhaps a hundred and twenty times. So the
// page keeps the last few frames, each with the time its step ran, and draws
// the moment one step ago: always between two frames it has, and as far
// between them as that moment is. A step drawn once, twice or three times as
// the two clocks drift was the stutter.
const STEP = 1000 / 60;
const frames = [];

// a, as near b as an axis that repeats every span allows.
const near = (a, b, span) => b + ((((a - b) % span) + span + span / 2) % span) - span / 2;

// A sprite part of the way from where it was to where it is. One that jumped,
// through a teleporter or a death, is drawn where it is.
function between(from, to, t, fieldWidth, fieldHeight) {
  const x = near(from.x, to.x, fieldWidth);
  const y = near(from.y, to.y, fieldHeight);
  if (Math.abs(x - to.x) > 3 * CELL || Math.abs(y - to.y) > 3 * CELL) return to;
  return { ...to, x: x + (to.x - x) * t, y: y + (to.y - y) * t, turn: from.turn + (to.turn - from.turn) * t };
}

function blend(a, b, t) {
  // A new level, or a swap of layer, starts afresh.
  if (a.name !== b.name || a.night !== b.night) return b;
  const [fieldWidth, fieldHeight] = [b.width * CELL, b.height * CELL];
  const by = (list) => new Map(list.map((s) => [s.id, s]));
  const eggs = by(a.sprites);
  const blades = by(a.blades);
  const move = (list, before) =>
    list.map((s) => (before.has(s.id) ? between(before.get(s.id), s, t, fieldWidth, fieldHeight) : s));
  const camera = between({ x: a.camX, y: a.camY, turn: 0 }, { x: b.camX, y: b.camY, turn: 0 }, t, fieldWidth, fieldHeight);
  return {
    ...b,
    sprites: move(b.sprites, eggs),
    blades: move(b.blades, blades),
    camX: camera.x,
    camY: camera.y,
    angle: a.angle + (b.angle - a.angle) * t,
  };
}

// Positions arrive in 256ths of a pixel, so the page can draw between
// pixels. It works in pixels from here on.
const UNIT = 256;
function inPixels(frame) {
  const scale = (s) => ({ ...s, x: s.x / UNIT, y: s.y / UNIT });
  return {
    ...frame,
    sprites: frame.sprites.map(scale),
    blades: frame.blades.map(scale),
    camX: frame.camX / UNIT,
    camY: frame.camY / UNIT,
  };
}

function paint() {
  const shown = performance.timeOrigin + performance.now() - STEP;
  // Keep the newest frame at or before that moment, and everything after it.
  while (frames.length > 2 && frames[1].at <= shown) frames.shift();
  if (frames.length >= 2) {
    const [a, b] = frames;
    const t = Math.min(1, Math.max(0, (shown - a.at) / (b.at - a.at)));
    draw(blend(a.frame, b.frame, t));
  } else if (frames.length === 1) {
    draw(frames[0].frame);
  }
  requestAnimationFrame(paint);
}

if (!crossOriginIsolated) {
  status.textContent = 'Serve this page with web/serve.mjs';
} else {
  status.textContent = 'Loading';
  const worker = new Worker('worker.js', { type: 'module' });
  worker.onmessage = ({ data }) => {
    if ('frame' in data) {
      frames.push({ frame: inPixels(data.frame), at: data.at });
      // A hidden page draws nothing, and its frames would pile up.
      if (frames.length > 60) frames.splice(0, frames.length - 60);
    }
  };
  worker.onerror = (event) => {
    status.textContent = 'The game stopped';
    console.error(event.message);
  };
  worker.postMessage({ shared });
  requestAnimationFrame(paint);
}
