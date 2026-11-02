// The platformer's level files, in the JSON the original reads and writes,
// and the strings the port keeps a level in: one character for each cell,
// row after row, by the table below, and a turn for each, 0 to 3 quarter
// turns clockwise. See levels.hnd. The port has no JSON reader, so the host
// changes one into the other: convert.mjs for the levels the game is built
// with, and the worker for a level the editor saves or loads.

// Every tile the platformer has, by the name its JSON writes, and its
// character. tiles.hnd has the same table.
export const codes = {
  Sky: '.', Ground: '#', Mud: 'm', Fabric: 'f', Crate: 'c', WorkSurface: 'w',
  TableCloth: 't', Cacti: '^', Plant: 'p', Goal: 'G', NightDoor: 'N', Splitter: '%',
  'Teleport:Blue': '1', 'Teleport:Orange': '2', 'Teleport:Green': '3', 'Teleport:Pink': '4',
  'Door:Pink:Closed': 'd', 'Door:Pink:Open': 'D', 'Door:Green:Closed': 'e', 'Door:Green:Open': 'E',
  'Switch:Pink': 's', 'Switch:Green': 'S', 'Plate:Pink': 'l', 'Plate:Green': 'L',
  'PlayerStart:Normal': '@', 'PlayerStart:Heavy': 'H', 'PlayerStart:Sticky': 'Y',
  'PlayerStart:Bouncy': 'b', 'PlayerStart:Float': 'F',
  'Enemy:Saw': 'x', 'Enemy:Drifter': 'z', 'Enemy:SawVertical': 'v',
};
const turns = { Q0: '0', Q1: '1', Q2: '2', Q3: '3' };
const tiles = Object.fromEntries(Object.entries(codes).map(([name, code]) => [code, name]));

// A cell is a bare tile, or { tile, rot } when it is turned. A tile is a
// name, or one key whose value is a name or a list of names. A door has
// two: its colour and whether it is shut.
function key(tile) {
  if (typeof tile === 'string') return tile;
  const [name, value] = Object.entries(tile)[0];
  return [name, ...[value].flat()].join(':');
}

function tileOf(name) {
  const [first, ...rest] = name.split(':');
  if (rest.length === 0) return first;
  return { [first]: rest.length === 1 ? rest[0] : rest };
}

// One layer's rows, as a row of characters and a row of turns each.
export function layer(rows) {
  const cells = rows.map((row) => row.map((cell) => {
    const tile = cell.tile !== undefined ? cell.tile : cell;
    const code = codes[key(tile)];
    if (!code) throw new Error(`no character for ${JSON.stringify(tile)}`);
    return [code, turns[cell.rot ?? 'Q0']];
  }));
  return {
    tiles: cells.map((row) => row.map(([code]) => code).join('')),
    turns: cells.map((row) => row.map(([, turn]) => turn).join('')),
  };
}

// A level file as the game takes it, with jco's names for the fields, or
// undefined if it is not a level.
export function fromJson(text) {
  try {
    const json = JSON.parse(text);
    const day = layer(json.tiles);
    const night = json.night ? layer(json.night) : { tiles: [], turns: [] };
    return {
      name: String(json.name ?? 'untitled'),
      width: json.width,
      height: json.height,
      tiles: day.tiles.join(''),
      turns: day.turns.join(''),
      night: night.tiles.join(''),
      nightTurns: night.turns.join(''),
    };
  } catch (error) {
    console.error('not a level file', error);
    return undefined;
  }
}

function rowsOf(codesText, turnsText, width, height) {
  const rows = [];
  for (let y = 0; y < height; y++) {
    const row = [];
    for (let x = 0; x < width; x++) {
      const i = y * width + x;
      const tile = tileOf(tiles[codesText[i]] ?? 'Sky');
      const turn = Number(turnsText[i] ?? '0');
      row.push(turn === 0 ? tile : { tile, rot: `Q${turn}` });
    }
    rows.push(row);
  }
  return rows;
}

// A level the game gives, as a file the original reads. A level without a
// night layer has no night field, as from_grids writes it.
export function toJson(level) {
  const json = {
    name: level.name,
    width: level.width,
    height: level.height,
    tiles: rowsOf(level.tiles, level.turns, level.width, level.height),
  };
  if (level.night !== '') json.night = rowsOf(level.night, level.nightTurns, level.width, level.height);
  return JSON.stringify(json, null, 2);
}
