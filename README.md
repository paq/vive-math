# vive-math

Vibe-driven math with AI, kept honest by Lean 4.

This is a personal archive of mathematical explorations, Lean 4 formalizations, and accompanying papers. Literature novelty is unchecked, and pull requests are not accepted.

## Structure

Each topic lives in its own directory under `projects/<topic>/`:

- `README.md` — concise summary, verification status, and build instructions
- `paper/` — Typst source (`.typ`) and compiled PDF (`.pdf`)
- `lean/` — self-contained Lake project with pinned toolchain and dependencies

## Projects

| Project | Topic | Artifacts | Status |
| --- | --- | --- | --- |
| [`cerny`](projects/cerny/) | Reset threshold bounds and subcubic obstructions (Černý conjecture) | [Lean 4](projects/cerny/lean/), [Paper (PDF)](projects/cerny/paper/cerny.pdf) | Formalized (210 modules, Lean 4.36.0); literature novelty unchecked |

## License

MIT License. See [LICENSE](LICENSE).
