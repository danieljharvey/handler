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
const [UP, DOWN, ENTER, SPACE, ESCAPE, DIGIT] = [9, 10, 11, 12, 13, 14];
const [LETTER, DRAG, LOADED] = [15, 16, 17];
const BADGE_R = 17;
const YELLOW = '#ffd23f';

const screen = document.getElementById('screen');
const status = document.getElementById('status');

const shared = new SharedArrayBuffer(512);
const keys = new Int32Array(shared);
keys[DIGIT] = -1;
// A level file's text, for the worker to read. See worker.js.
const file = new SharedArrayBuffer(1 << 20);

// The newest frame, so a click knows whether it is on the editor.
let latest;

// Left and right are held. Every other key is a press, taken once by the
// game: up and W jump and move up the menu, space jumps and plays the row
// picked, and down and S move down it. A letter goes to the game as itself
// too, for the editor and for E. The game decides what each means in the
// mode it is in.
const held = { ArrowLeft: LEFT, a: LEFT, ArrowRight: RIGHT, d: RIGHT };
const pressed = {
  ArrowUp: [JUMP, UP], w: [JUMP, UP], ' ': [JUMP, SPACE],
  ArrowDown: [DOWN], s: [DOWN], Enter: [ENTER], Escape: [ESCAPE], Tab: [SWITCH],
};
document.addEventListener('keydown', (event) => {
  if (event.metaKey || event.ctrlKey || event.altKey) return;
  const letter = /^[a-z]$/i.test(event.key);
  if (letter && !event.repeat) Atomics.store(keys, LETTER, event.key.toLowerCase().charCodeAt(0));
  if (event.key in held) Atomics.store(keys, held[event.key], 1);
  else if (event.key in pressed) {
    if (!event.repeat) for (const slot of pressed[event.key]) Atomics.store(keys, slot, 1);
  } else if (/^[0-9]$/.test(event.key)) {
    if (!event.repeat) Atomics.store(keys, DIGIT, Number(event.key));
  } else if (!letter) return;
  event.preventDefault();
});
document.addEventListener('keyup', (event) => {
  if (event.key in held) Atomics.store(keys, held[event.key], 0);
});

// A click on an egg, or on a badge, takes that egg. The game decides which,
// from where the click was in the view. The editor is a canvas of its own
// size, drawn smaller in a small window, so a click there is in its pixels.
// While the button is down, the place follows the mouse, for the editor to
// paint along.
function place(event) {
  const box = screen.getBoundingClientRect();
  const scale = latest?.editing ? latest.editorW / box.width : 1;
  Atomics.store(keys, PRESS_X, Math.round((event.clientX - box.left) * scale));
  Atomics.store(keys, PRESS_Y, Math.round((event.clientY - box.top) * scale));
}
screen.addEventListener('mousedown', (event) => {
  place(event);
  Atomics.store(keys, PRESS, 1);
  Atomics.store(keys, DRAG, 1);
});
screen.addEventListener('mousemove', (event) => {
  if (Atomics.load(keys, DRAG) === 1) place(event);
});
for (const name of ['mouseup', 'mouseleave']) {
  screen.addEventListener(name, () => Atomics.store(keys, DRAG, 0));
}

// The fingers, in the slots worker.js reads. In play the game takes every
// touch, and the browser gets none, or it would scroll the page on a drag
// and zoom on a double tap. In the menu and the editor the browser makes
// its mouse events from a tap, and those drive them, as the original's do.
const FINGERS = 32;
const FINGER_SLOTS = 8;
const FINGER_WORDS = 8;
const slotOf = (id) => {
  for (let i = 0; i < FINGER_SLOTS; i++) {
    const at = FINGERS + i * FINGER_WORDS;
    if (Atomics.load(keys, at) === 1 && Atomics.load(keys, at + 1) === id && Atomics.load(keys, at + 6) === 0) return at;
  }
  return -1;
};
function inView(touch) {
  const box = screen.getBoundingClientRect();
  return [Math.round(touch.clientX - box.left), Math.round(touch.clientY - box.top)];
}
screen.addEventListener('touchstart', (event) => {
  if (!latest?.playing) return;
  event.preventDefault();
  for (const touch of event.changedTouches) {
    const [x, y] = inView(touch);
    for (let i = 0; i < FINGER_SLOTS; i++) {
      const at = FINGERS + i * FINGER_WORDS;
      if (Atomics.load(keys, at) !== 0) continue;
      for (const [k, v] of [[1, touch.identifier | 0], [2, x], [3, y], [4, x], [5, y], [6, 0], [7, 0]]) Atomics.store(keys, at + k, v);
      Atomics.store(keys, at, 1);
      break;
    }
  }
}, { passive: false });
screen.addEventListener('touchmove', (event) => {
  if (latest?.playing) event.preventDefault();
  for (const touch of event.changedTouches) {
    const at = slotOf(touch.identifier | 0);
    if (at < 0) continue;
    const [x, y] = inView(touch);
    Atomics.store(keys, at + 4, x);
    Atomics.store(keys, at + 5, y);
  }
}, { passive: false });
for (const [name, ended] of [['touchend', 1], ['touchcancel', 2]]) {
  screen.addEventListener(name, (event) => {
    if (latest?.playing) event.preventDefault();
    for (const touch of event.changedTouches) {
      const at = slotOf(touch.identifier | 0);
      if (at >= 0) Atomics.store(keys, at + 6, ended);
    }
  }, { passive: false });
}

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
  const { squares, sprites, blades, bits, badges, width, height, camX: cam_x, camY: cam_y, angle, playing, level, title, titleStrength, score, night, hurt, won, hint } = frame;
  if (frame.editing) return drawEditor(frame);
  if (!playing) return drawMenu(frame);
  status.textContent = `Level ${level} · Score ${score}`;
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
  // turned about it by the angle, which is in hundredths of a degree. A death
  // shakes it, less and less as the flash fades, the way the original's
  // render does. The shake is in pixels of the window, so it is the same at
  // any turn of the board.
  const flash = hurt / 60;
  const [shakeX, shakeY] = [Math.sin(flash * 92) * flash * 22, Math.cos(flash * 71) * flash * 22];
  const world = () => {
    context.translate(w / 2 + shakeX, h / 2 + shakeY);
    context.rotate((angle / 100) * (Math.PI / 180));
    context.scale(ZOOM, ZOOM);
    context.translate(-cam_x, -cam_y);
  };
  context.save();
  world();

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

  // The stick under a walking finger: a faint ring where it landed and a dot
  // where it is. And the ring round an egg a finger rests on, filling until
  // it takes the egg, so a hold is not a wait with no sign of anything.
  if (frame.stick) {
    const { ox, oy, x, y } = frame.stick;
    context.strokeStyle = 'rgba(255, 255, 255, 0.30)';
    context.lineWidth = 2;
    context.beginPath();
    context.arc(ox, oy, 32, 0, Math.PI * 2);
    context.stroke();
    context.fillStyle = 'rgba(255, 210, 63, 0.55)';
    context.beginPath();
    context.arc(x, y, 14, 0, Math.PI * 2);
    context.fill();
  }
  if (frame.hold) {
    const { x, y, progress } = frame.hold;
    const top = -Math.PI / 2;
    context.lineWidth = 4;
    context.strokeStyle = 'rgba(255, 255, 255, 0.35)';
    context.beginPath();
    context.arc(x, y, 34, 0, Math.PI * 2);
    context.stroke();
    context.strokeStyle = YELLOW;
    context.beginPath();
    context.arc(x, y, 34, top, top + Math.PI * 2 * Math.min(1, progress / 100));
    context.stroke();
  }

  // A cool cast over the night, a red flash after a death, and a word for a
  // won level, over the whole window.
  const overlay = (colour) => {
    context.fillStyle = colour;
    context.fillRect(0, 0, w, h);
  };
  if (night) overlay('rgba(42, 76, 156, 0.16)');
  if (hurt > 0) overlay(`rgba(192, 57, 43, ${Math.min(1, flash * 1.5)})`);
  // The won banner, with what comes next under it.
  context.textAlign = 'center';
  context.textBaseline = 'middle';
  if (won) {
    overlay('rgba(14, 14, 18, 0.5)');
    context.fillStyle = '#7ee787';
    context.font = 'bold 48px system-ui, sans-serif';
    context.fillText('You win!', w / 2, h / 2);
    context.fillStyle = '#e6e6e6';
    context.font = '18px system-ui, sans-serif';
    context.fillText(hint, w / 2, h / 2 + 34);
  }
  // The confetti and the shell, over everything and the banner too, but in
  // the world, so each bit flies from where its egg was. Each is a square
  // that fades as it ages.
  if (bits.length > 0) {
    context.save();
    world();
    for (const { x, y, size, colour, left } of bits) {
      context.globalAlpha = Math.min(1, Math.max(0, left / 100));
      context.fillStyle = colour;
      for (const bx of laps(x, cam_x, fieldWidth, reach[0])) {
        for (const by of laps(y, cam_y, fieldHeight, reach[1])) {
          context.fillRect(bx - size / 2, by - size / 2, size, size);
        }
      }
    }
    context.restore();
  }
  // The title card, with a dark shadow so it reads over any tile.
  if (titleStrength > 0) {
    context.save();
    context.globalAlpha = titleStrength / 100;
    context.font = 'bold 30px system-ui, sans-serif';
    context.fillStyle = 'rgba(3, 4, 11, 0.75)';
    context.fillText(title, w / 2 + 2, h * 0.36 + 2);
    context.fillStyle = YELLOW;
    context.fillText(title, w / 2, h * 0.36);
    context.restore();
  }
  drawMenuButton(context, w);
}

// The menu button in the top right corner: three bars in a square.
function drawMenuButton(context, w) {
  const [size, pad] = [40, 4];
  const [x, y] = [w - size - pad, pad];
  context.fillStyle = 'rgba(255, 255, 255, 0.10)';
  context.fillRect(x, y, size, size);
  context.strokeStyle = 'rgba(255, 210, 63, 0.55)';
  context.lineWidth = 1;
  context.strokeRect(x + 0.5, y + 0.5, size - 1, size - 1);
  context.fillStyle = YELLOW;
  const [barW, barH] = [size * 0.5, Math.max(2, size * 0.08)];
  for (let i = 0; i < 3; i++) {
    context.fillRect(x + (size - barW) / 2, y + size * 0.3 + i * size * 0.2 - barH / 2, barW, barH);
  }
}

// The editor, as render_editor draws it: the palette along the top, with the
// tile picked outlined, its name, the keys, and which layer is painted, and
// the layer under it, every cell and a faint grid. The canvas keeps its own
// size, and is drawn smaller if the window is.
const PALETTE = { cols: 11, tile: 40, pad: 4 };
const EDIT_HINT = 'paint · re-click rotates · N layer · S save · L load · C clear · Enter play';
function drawEditor({ squares, palette, tool, toolTitle, editNight, editorW: w, editorH: h, header, width, height }) {
  status.textContent = 'Level editor';
  const ratio = window.devicePixelRatio || 1;
  const [vw, vh] = view();
  const shown = Math.min(1, vw / w, vh / h);
  fit(w * shown, h * shown, ratio);
  const context = screen.getContext('2d');
  context.setTransform(ratio * shown, 0, 0, ratio * shown, 0, 0);
  context.fillStyle = '#0e0e12';
  context.fillRect(0, 0, w, h);

  const tile = (square, x, y, size) => {
    const art = picture(square.img, square.tint || 'none');
    if (!art) return;
    context.save();
    context.translate(x + size / 2, y + size / 2);
    context.rotate((square.turn * Math.PI) / 2);
    context.drawImage(art, 0, 0, Math.min(art.width, FRAME), art.height, -size / 2, -size / 2, size, size);
    context.restore();
  };

  // The layer painted. The night is a dark blue, so it is never taken for
  // the day.
  if (editNight) {
    context.fillStyle = '#0b1024';
    context.fillRect(0, header, width * CELL, height * CELL);
  }
  for (const square of squares) tile(square, square.x * CELL, header + square.y * CELL, CELL);
  context.strokeStyle = 'rgba(255, 255, 255, 0.08)';
  context.lineWidth = 1;
  context.beginPath();
  for (let x = 0; x <= width; x++) {
    context.moveTo(x * CELL, header);
    context.lineTo(x * CELL, h);
  }
  for (let y = 0; y <= height; y++) {
    context.moveTo(0, header + y * CELL);
    context.lineTo(width * CELL, header + y * CELL);
  }
  context.stroke();

  // The palette.
  const { cols, tile: size, pad } = PALETTE;
  const step = size + pad;
  context.fillStyle = '#1c1c24';
  context.fillRect(0, 0, w, header);
  palette.forEach((square, i) => {
    const [x, y] = [pad + square.x * step, pad + square.y * step];
    tile(square, x, y, size);
    if (i === tool) {
      context.strokeStyle = YELLOW;
      context.lineWidth = 3;
      context.strokeRect(x - 1.5, y - 1.5, size + 3, size + 3);
    }
  });
  const rows = Math.ceil(palette.length / cols);
  const textY = pad + rows * step + 15;
  context.textAlign = 'left';
  context.textBaseline = 'alphabetic';
  context.font = '14px system-ui, sans-serif';
  context.fillStyle = '#e6e6e6';
  context.fillText(toolTitle, pad, textY);
  context.fillStyle = '#8a8a92';
  context.fillText(EDIT_HINT, pad + 130, textY);
  context.fillStyle = editNight ? '#8ab4ff' : YELLOW;
  context.fillText(editNight ? 'NIGHT' : 'DAY', w - 56, textY);
  drawMenuButton(context, w);
}

// A level the editor saves: kept in the browser, and handed to the player as
// a file, as the original's platform does.
function save(json) {
  try {
    localStorage.setItem('platformer-level', json);
  } catch (error) {
    console.error('cannot keep the level', error);
  }
  const link = document.createElement('a');
  link.href = `data:application/json;charset=utf-8,${encodeURIComponent(json)}`;
  link.download = 'level.json';
  link.click();
}

// Ask for a level file, and put its text where the worker reads it.
function pick() {
  const input = document.createElement('input');
  input.type = 'file';
  input.accept = '.json,application/json';
  input.addEventListener('change', async () => {
    const chosen = input.files?.[0];
    if (!chosen) return;
    const bytes = new TextEncoder().encode(await chosen.text());
    if (bytes.length > file.byteLength) return console.error('the level file is too big');
    new Uint8Array(file).set(bytes);
    Atomics.store(keys, LOADED, bytes.length);
  });
  input.click();
}

// The level menu, on the game's sunset, with the row picked lit. The last
// row opens the editor.
function drawMenu({ rows: levels, picked, layout }) {
  const rows = [...levels, 'Level Editor  (blank)'];
  status.textContent = 'Pick a level';
  const ratio = window.devicePixelRatio || 1;
  const [w, h] = view();
  fit(w, h, ratio);
  const context = screen.getContext('2d');
  context.setTransform(ratio, 0, 0, ratio, 0, 0);
  const sky = context.createLinearGradient(0, 0, 0, h);
  for (const [at, colour] of [[0, '#241a3a'], [0.55, '#6b3a63'], [1, '#f4a15c']]) sky.addColorStop(at, colour);
  context.fillStyle = sky;
  context.fillRect(0, 0, w, h);
  const { top, rowH, boxH, boxW, left } = layout;
  context.textAlign = 'center';
  context.textBaseline = 'alphabetic';
  rows.forEach((name, i) => {
    const y = top + i * rowH;
    if (i === picked) {
      context.fillStyle = 'rgba(255, 210, 63, 0.16)';
      context.fillRect(left, y, boxW, boxH);
      context.strokeStyle = YELLOW;
      context.lineWidth = 2;
      context.strokeRect(left, y, boxW, boxH);
    }
    context.fillStyle = i === picked ? '#ffffff' : '#d9d2e6';
    context.font = '19px system-ui, sans-serif';
    context.fillText(i < levels.length ? `${i + 1}.  ${name}` : name, w / 2, y + boxH - 11);
  });
  context.fillStyle = '#e7d9c8';
  context.font = '14px system-ui, sans-serif';
  context.fillText(`↑/↓ or 1–${Math.min(levels.length, 9)} to choose · Enter to play · tap a level`, w / 2, h - 18);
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
  const turn = to.turn === undefined ? {} : { turn: from.turn + (to.turn - from.turn) * t };
  return { ...to, x: x + (to.x - x) * t, y: y + (to.y - y) * t, ...turn };
}

function blend(a, b, t) {
  // A new level, a swap of layer, or the menu, starts afresh.
  if (a.level !== b.level || a.playing !== b.playing || a.night !== b.night || !b.playing) return b;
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
    bits: move(b.bits, by(a.bits)),
    hurt: a.hurt + (b.hurt - a.hurt) * t,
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
    bits: frame.bits.map((b) => ({ ...scale(b), size: b.size / UNIT })),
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
    if ('save' in data) save(data.save);
    if ('pick' in data) pick();
    if ('frame' in data) {
      latest = data.frame;
      frames.push({ frame: inPixels(data.frame), at: data.at });
      // A hidden page draws nothing, and its frames would pile up.
      if (frames.length > 60) frames.splice(0, frames.length - 60);
    }
  };
  worker.onerror = (event) => {
    status.textContent = 'The game stopped';
    console.error(event.message);
  };
  worker.postMessage({ shared, file });
  requestAnimationFrame(paint);
}
