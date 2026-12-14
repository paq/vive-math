# vive-math

A personal public archive of mathematical investigations, Lean 4 formalizations, and accompanying papers.

This is a personal archive; pull requests are not accepted.

## Structure

Each topic lives in its own directory under `projects/<topic>/`:

- `README.md` — concise summary, verification status, and build instructions
- `paper/` — Typst source (`.typ`) and compiled PDF (`.pdf`)
- `lean/` — self-contained Lake project with pinned toolchain and dependencies

## Projects

| Project | Topic | Artifacts | Status |
| --- | --- | --- | --- |
| [`cerny`](projects/cerny/) | Reset threshold bounds for synchronizing automata (Černý conjecture) | [Lean 4](projects/cerny/lean/), [Paper (PDF)](projects/cerny/paper/cerny.pdf) | Formalized (Lean 4.36.0); literature novelty unchecked |

## License

MIT License. See [LICENSE](LICENSE).
