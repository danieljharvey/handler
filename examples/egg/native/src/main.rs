//! It Is The Egg in a window.
//!
//! The game is the same component the browser plays, built from
//! `examples/egg/browser.hnd`. wasmtime runs it, and this is its host: it
//! gives the component the three effects it imports, and draws each frame
//! with macroquad the way `web/main.js` draws it on a canvas.
//!
//! The game never returns, so it runs on a thread of its own, the way it runs
//! in a worker in a browser. `frame` is a whole frame, its tiles and sprites
//! as two lists, and it goes to the window. `key` takes the last key the window saw.
//! `sleep` waits until a time `ms` after the last one it woke at, so the time
//! the game spends between two sleeps does not make the game slower.
//!
//! The imports are defined by name, with a Rust type for the record a frame
//! is. wasmtime checks it against the component when it links, so this needs
//! no WIT file from the build, and a frame that changes shape is an error
//! before the game starts.

use macroquad::prelude::*;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use wasmtime::component::{Component, ComponentType, Lift, Linker};
use wasmtime::{Config, Engine, Result, Store, format_err};

/// A tile is 64 pixels, the size of the original's pictures.
const TILE: f32 = 64.0;

/// What the game calls each key. 3 and 4 turn the board, and 5 ends the game.
const LEFT: i32 = 3;
const RIGHT: i32 = 4;
const QUIT: i32 = 5;

/// A tile at a place on the board, in tiles.
#[derive(Clone, ComponentType, Lift)]
#[component(record)]
struct Square {
    x: i32,
    y: i32,
    img: String,
}

/// A player at a place on the board, in pixels, and which frame of its
/// picture to show.
#[derive(Clone, ComponentType, Lift)]
#[component(record)]
struct Sprite {
    x: i32,
    y: i32,
    img: String,
    frame: i32,
}

/// One frame, its fields in the order the world declares them.
#[derive(Clone, ComponentType, Lift)]
#[component(record)]
struct Frame {
    squares: Vec<Square>,
    sprites: Vec<Sprite>,
    level: i32,
    score: i32,
    angle: i32,
    width: i32,
    height: i32,
}

/// Keys pressed at set ticks, for a bench: the ones `tickbench.mjs` in the
/// scratch benches presses, so the two hosts play the same game.
const BENCH_KEYS: [(u32, i32); 5] = [
    (60, RIGHT),
    (180, RIGHT),
    (300, LEFT),
    (420, RIGHT),
    (500, LEFT),
];

/// What the game thread and the window share.
#[derive(Default)]
struct Shared {
    /// The last key pressed and not yet read, or 0.
    key: AtomicI32,
    /// The last whole frame, until the window draws it.
    latest: Mutex<Option<Frame>>,
    /// How the game ended: its score, or what went wrong.
    ended: Mutex<Option<std::result::Result<i32, String>>>,
}

/// Run the game to its end, and give back its score.
///
/// With a bench, the game does not sleep, the keys are 'BENCH_KEYS', it
/// ends after that many ticks, and the time each tick took is printed.
fn play(component: &Path, shared: Arc<Shared>, bench: Option<u32>) -> Result<i32> {
    let mut config = Config::new();
    config
        .wasm_component_model(true)
        .wasm_gc(true)
        .wasm_function_references(true)
        .wasm_tail_call(true);
    // The GC heap starts at nothing and grows a little each time it runs
    // out, so a game that allocates every frame collects far more often
    // than it needs to, and how often depends on the order things happen
    // to be allocated in. Starting it big enough for the game took a tick
    // from 0.49 ms to 0.36 ms, and made it steady. EGG_GC_HEAP sets another
    // size, in bytes.
    let heap = std::env::var("EGG_GC_HEAP")
        .ok()
        .and_then(|n| n.parse::<u64>().ok());
    config.gc_heap_initial_size(heap.unwrap_or(64 << 20));
    let engine = Engine::new(&config)?;
    let component = Component::from_file(&engine, component)
        .map_err(|e| format_err!("reading {}: {e}", component.display()))?;
    let mut linker = Linker::<()>::new(&engine);

    let frames = shared.clone();
    let ticks = Arc::new(Mutex::new(Vec::<Duration>::new()));
    let last_frame = Mutex::new(Instant::now());
    let timed = ticks.clone();
    linker.instance("handler:program/canvas")?.func_wrap(
        "frame",
        move |_, (frame,): (Frame,)| {
            let now = Instant::now();
            let previous = std::mem::replace(&mut *last_frame.lock().unwrap(), now);
            timed.lock().unwrap().push(now - previous);
            *frames.latest.lock().unwrap() = Some(frame);
            Ok(())
        },
    )?;

    let keys = shared.clone();
    let reads = AtomicI32::new(0);
    linker
        .instance("handler:program/keys")?
        .func_wrap("key", move |_, (): ()| {
            let pressed = keys.key.swap(0, Ordering::SeqCst);
            let key = match bench {
                None => pressed,
                Some(total) => {
                    let n = reads.fetch_add(1, Ordering::SeqCst) as u32 + 1;
                    let scheduled = BENCH_KEYS
                        .iter()
                        .find(|(at, _)| *at == n)
                        .map(|(_, key)| *key);
                    if n >= total {
                        QUIT
                    } else {
                        scheduled.unwrap_or(0)
                    }
                }
            };
            Ok((key,))
        })?;

    let wake = Mutex::new(Instant::now());
    linker
        .instance("handler:program/clock")?
        .func_wrap("sleep", move |_, (ms,): (i32,)| {
            if bench.is_some() {
                return Ok(());
            }
            let mut wake = wake.lock().unwrap();
            let now = Instant::now();
            *wake = (*wake + Duration::from_millis(ms.max(0) as u64)).max(now);
            std::thread::sleep(*wake - now);
            Ok(())
        })?;

    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let run = instance.get_typed_func::<(), (i32,)>(&mut store, "run")?;
    let (score,) = run.call(&mut store, ())?;
    if bench.is_some() {
        let mut times = ticks.lock().unwrap().clone();
        // The first frame waits for the game to load.
        times.remove(0);
        times.sort();
        let at = |p: f64| times[((times.len() - 1) as f64 * p) as usize].as_secs_f64() * 1000.0;
        eprintln!(
            "ticks {} score {score} | ms/tick median {:.2} p90 {:.2} max {:.2}",
            times.len() + 1,
            at(0.5),
            at(0.9),
            at(1.0)
        );
    }
    Ok(score)
}

/// Each picture is loaded the first time a frame names it. A path the game
/// gives starts with a slash, from the root the browser serves.
struct Pictures {
    root: PathBuf,
    loaded: HashMap<String, Option<Texture2D>>,
}

impl Pictures {
    fn get(&mut self, path: &str) -> Option<Texture2D> {
        let root = &self.root;
        self.loaded
            .entry(path.to_string())
            .or_insert_with(|| {
                let bytes = std::fs::read(root.join(path.trim_start_matches('/'))).ok()?;
                let texture = Texture2D::from_file_with_format(&bytes, None);
                texture.set_filter(FilterMode::Nearest);
                Some(texture)
            })
            .clone()
    }
}

/// The board on a texture of its own, a tile 64 pixels wide, with each
/// player turned back by the angle so it stays upright when the whole board
/// is turned forward.
fn draw_board(frame: &Frame, pictures: &mut Pictures, target: &RenderTarget) {
    let width = frame.width as f32 * TILE;
    let height = frame.height as f32 * TILE;
    let mut camera = Camera2D::from_display_rect(Rect::new(0.0, 0.0, width, height));
    camera.render_target = Some(target.clone());
    set_camera(&camera);
    clear_background(BLANK);
    for square in &frame.squares {
        if let Some(picture) = pictures.get(&square.img) {
            draw_texture(
                &picture,
                square.x as f32 * TILE,
                square.y as f32 * TILE,
                WHITE,
            );
        }
    }
    let turn = (frame.angle as f32).to_radians();
    for sprite in &frame.sprites {
        let Some(picture) = pictures.get(&sprite.img) else {
            continue;
        };
        // A picture one tile wide has one frame.
        let along = if picture.width() > TILE {
            sprite.frame as f32 * TILE
        } else {
            0.0
        };
        draw_texture_ex(
            &picture,
            sprite.x as f32,
            sprite.y as f32,
            WHITE,
            DrawTextureParams {
                dest_size: Some(vec2(TILE, TILE)),
                source: Some(Rect::new(along, 0.0, TILE, TILE)),
                rotation: -turn,
                ..Default::default()
            },
        );
    }
    set_default_camera();
}

/// The original's background: a gradient from top to bottom, behind the
/// board.
fn draw_gradient(left: f32, top: f32, side: f32) {
    let stops = [
        (0.0, Color::from_hex(0xdd8888)),
        (0.6, Color::from_hex(0x192b34)),
        (0.8, Color::from_hex(0x102029)),
        (1.0, Color::from_hex(0x152b26)),
    ];
    let mut vertices = Vec::new();
    let mut indices = Vec::new();
    for (i, (at, colour)) in stops.iter().enumerate() {
        let y = top + at * side;
        vertices.push(Vertex::new(left, y, 0.0, 0.0, 0.0, *colour));
        vertices.push(Vertex::new(left + side, y, 0.0, 1.0, 0.0, *colour));
        if i > 0 {
            let base = (i as u16 - 1) * 2;
            indices.extend_from_slice(&[base, base + 1, base + 2, base + 1, base + 3, base + 2]);
        }
    }
    draw_mesh(&Mesh {
        vertices,
        indices,
        texture: None,
    });
}

fn window_conf() -> Conf {
    Conf {
        window_title: "It Is The Egg".to_owned(),
        window_width: 720,
        window_height: 768,
        ..Default::default()
    }
}

#[macroquad::main(window_conf)]
async fn main() {
    let mut args = std::env::args().skip(1);
    let (Some(component), Some(pictures)) = (args.next(), args.next()) else {
        eprintln!("usage: egg-native <component.wasm> <folder with img/>");
        std::process::exit(2);
    };
    // EGG_BENCH is a number of ticks to play as fast as they run. See 'play'.
    let bench = std::env::var("EGG_BENCH")
        .ok()
        .and_then(|n| n.parse::<u32>().ok());
    // A picture of one window, for a check that has no screen to look at:
    // EGG_SHOT is where to write it, EGG_SHOT_AT the frame to take it at,
    // and EGG_PRESS_AT a frame to press right at first.
    let shot = std::env::var("EGG_SHOT").ok();
    let number = |name: &str| std::env::var(name).ok().and_then(|n| n.parse::<u32>().ok());
    let (shot_at, press_at) = (number("EGG_SHOT_AT").unwrap_or(60), number("EGG_PRESS_AT"));

    let shared = Arc::new(Shared::default());
    let game = shared.clone();
    let component = PathBuf::from(component);
    std::thread::spawn(move || {
        let ended = play(&component, game.clone(), bench).map_err(|e| format!("{e:#}"));
        *game.ended.lock().unwrap() = Some(ended);
    });

    let mut pictures = Pictures {
        root: PathBuf::from(pictures),
        loaded: HashMap::new(),
    };
    let mut board: Option<(RenderTarget, i32, i32)> = None;
    let mut last: Option<Frame> = None;
    let mut drawn = 0u32;
    prevent_quit();
    loop {
        if is_quit_requested() || is_key_pressed(KeyCode::Escape) {
            shared.key.store(QUIT, Ordering::SeqCst);
            break;
        }
        if is_key_pressed(KeyCode::Left) || is_key_pressed(KeyCode::A) {
            shared.key.store(LEFT, Ordering::SeqCst);
        }
        if is_key_pressed(KeyCode::Right) || is_key_pressed(KeyCode::D) || press_at == Some(drawn) {
            shared.key.store(RIGHT, Ordering::SeqCst);
        }
        if let Some(frame) = shared.latest.lock().unwrap().take() {
            last = Some(frame);
        }

        clear_background(Color::from_hex(0x102029));
        let side = screen_width().min(screen_height() - 48.0).max(64.0);
        let left = (screen_width() - side) / 2.0;
        draw_gradient(left, 0.0, side);
        let status = match (&*shared.ended.lock().unwrap(), &last) {
            (Some(Ok(score)), _) => format!("The end · Score {score}"),
            (Some(Err(why)), _) => format!("The game stopped: {why}"),
            (None, Some(frame)) => {
                format!("Level {} · Score {}", frame.level, frame.score)
            }
            (None, None) => "Loading".to_owned(),
        };
        if let Some(frame) = &last {
            let (w, h) = (frame.width, frame.height);
            if !matches!(&board, Some((_, bw, bh)) if *bw == w && *bh == h) {
                let target = render_target(
                    (w.max(1) as f32 * TILE) as u32,
                    (h.max(1) as f32 * TILE) as u32,
                );
                target.texture.set_filter(FilterMode::Linear);
                board = Some((target, w, h));
            }
            let (target, _, _) = board.as_ref().unwrap();
            draw_board(frame, &mut pictures, target);
            draw_texture_ex(
                &target.texture,
                left,
                0.0,
                WHITE,
                DrawTextureParams {
                    dest_size: Some(vec2(side, side)),
                    rotation: (frame.angle as f32).to_radians(),
                    // A render target's texture is upside down.
                    flip_y: true,
                    ..Default::default()
                },
            );
            drawn += 1;
        }
        // A turned board reaches past its square, so the status has a strip
        // of its own on top.
        draw_rectangle(
            0.0,
            side,
            screen_width(),
            screen_height() - side,
            Color::from_hex(0x102029),
        );
        draw_text(&status, left + 8.0, side + 32.0, 28.0, WHITE);
        if bench.is_some() && shared.ended.lock().unwrap().is_some() {
            break;
        }
        if let Some(path) = &shot
            && drawn >= shot_at
        {
            get_screen_data().export_png(path);
            shared.key.store(QUIT, Ordering::SeqCst);
            break;
        }
        next_frame().await;
    }
    if let Some(Some(Err(why))) = shared.ended.lock().ok().map(|e| e.clone()) {
        eprintln!("the game stopped: {why}");
    }
}
