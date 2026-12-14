# Reset Threshold Bounds for Synchronizing Automata (Černý Conjecture)

Formalized results in Lean 4 on reset thresholds of synchronizing deterministic finite automata, accompanied by a self-contained exposition paper.

- **Verification status**: Formalized in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.
- **Originality status**: Literature novelty unchecked.

## Summary of Main Results

1. **Uniform Cubic Upper Bound** ([`Cerny/Cubic.lean`](lean/Cerny/Cubic.lean)):
   For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ (independent of the alphabet and transition function) such that every synchronizing $n$-state DFA with $n \ge N$ admits a reset word of length at most $(9/70 + \varepsilon)n^3$ (`CernyCubic.uniform`, with explicit finite version `CernyCubic.explicit_bound`).
2. **Canonical Weights and Unit Transfers** ([`Cerny/Mass.lean`](lean/Cerny/Mass.lean), [`Cerny/Canonical.lean`](lean/Cerny/Canonical.lean), [`Cerny/MassExamples.lean`](lean/Cerny/MassExamples.lean)):
   Existence and $n$-step fixed-point computation of the pointwise-greatest minimal-deficit weight function on strongly connected automata with a non-surjective letter, classification and truncation of unit-transfer letters, and a 5-state counterexample proving that nondecreasing preimage chains can require strictly greater deficit than the minimum.
3. **Quadratic Bounds via Multi-Layer Weights** ([`Cerny/Layers.lean`](lean/Cerny/Layers.lean)):
   Reset threshold bound $(n-1)^2$ for strongly connected automata with independently mobile weight layers of arbitrary height under unit-residual conditions (`CernyLayers.canonical_high_reset`, `CernyLayers.high_reset`, `CernyLayers.short_reset`).
4. **Quadratic Bounds for Two-Layer Automata** ([`Cerny/TwoLayers.lean`](lean/Cerny/TwoLayers.lean), [`Cerny/TwoLayerCycle.lean`](lean/Cerny/TwoLayerCycle.lean), [`Cerny/Weighted.lean`](lean/Cerny/Weighted.lean), [`Cerny/Standard.lean`](lean/Cerny/Standard.lean)):
   - Cut-crossing bound $(n-1)^2 - (m-2)$ without assuming a cyclic letter (`CernyMass.TwoLayers.System.short_reset`).
   - Bound $(n-1)^2$ with step-by-step nondecreasing canonical weight for ring-and-chain automata allowing external cycles on weight-2 states, covering Kari's 6-state automaton (`CernyBridge.TwoLayerCycle.Family.canonical_reset`, `Family.short_reset`).
5. **Exact Extension-Length Classification** ([`Cerny/Extension.lean`](lean/Cerny/Extension.lean), [`Cerny/Four.lean`](lean/Cerny/Four.lean), [`Cerny/Five.lean`](lean/Cerny/Five.lean)):
   In the standard ring-and-chain family ($m \ge 3, k \ge 1$), every nonempty proper subset extends in at most $n + 2$ steps, with equality if and only if $S = R \cup \{z_1, \dots, z_t\}$ for some $0 \le t < k$ (`CernyBridge.Standard.extension_classification`).

## Artifacts

- **Paper**: [`paper/cerny.typ`](paper/cerny.typ) | [`paper/cerny.pdf`](paper/cerny.pdf)
- **Lean 4 formalization**: [`lean/`](lean/)

## Build & Verification

### Lean 4

```sh
cd projects/cerny/lean
lake build
```

### Paper (Typst)

```sh
cd projects/cerny/paper
typst compile cerny.typ cerny.pdf
```
