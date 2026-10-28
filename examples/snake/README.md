# Snake

A game written in the language, to find out what using it for real is like.

```
just snake
```

Arrows or WASD steer, and `q` quits. The snake wraps round the edges, grows
when it eats, and the game ends when it runs into itself.

- `list.hnd`: a list, and what the game does with one.
- `text.hnd`: numbers as text, a digit at a time.
- `rules.hnd`: the rules. Every one is a function of the game.
- `main.hnd`: the loop, which is all that performs anything.
- `../terminal-host.mjs`: the host, which runs the component in a worker so
  a key can reach it while it waits. The egg uses it too.

Each file has tests beside its code, and `just test` runs them and builds the
game. `compiler --test examples/snake` runs them alone.
