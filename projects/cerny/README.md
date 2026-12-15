# Reset Threshold Bounds and Subcubic Obstructions for Synchronizing Automata (Černý Conjecture)

Formalized results in Lean 4 on reset thresholds of synchronizing deterministic finite automata, accompanied by a concise summary paper.

- **Verification status**: Formalized in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`, **210 modules**, ~44.7k lines) with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.
- **Open status**: Both the Černý conjecture $(n-1)^2$ and the general subcubic bound $C(n) = o(n^3)$ remain open.
- **Originality status**: Literature novelty unchecked.

## Summary of Main Results

1. **Uniform Cubic Upper Bound & Coefficient Limits** ([`Cerny/Cubic.lean`](lean/Cerny/Cubic.lean), [`Cerny/Certificate.lean`](lean/Cerny/Certificate.lean), [`Cerny/ContactOptimum.lean`](lean/Cerny/ContactOptimum.lean), [`Cerny/HalfPrice.lean`](lean/Cerny/HalfPrice.lean)):
   - For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ (independent of the alphabet and transition function) such that every synchronizing $n$-state DFA with $n \ge N$ admits a reset word of length at most $(109777747 / 10^9 + \varepsilon) n^3$, giving $100|w| < 11 n^3$ and $9|w| < n^3$ (`CernyCubic.uniform`, `eleven_hundredths`, `one_ninth`), backed by kernel-checked rational interval partitions (`Cerny.Certificate`, `Cerny.CornerTable`).
   - Explicit finite bound $(749/5832 + 21/J) n^3$ (`CernyCubic.explicit_bound`, via `Cerny.BlockRefinement`).
   - Minimax optimality of the two-line bound ($F_* \approx 0.109777343$ at $c_* \approx 0.473688$, unachievable at finite $n$) and prefix-suffix half-rank compression improving the main term to $7/64 = 0.109375$ for core defect $c \ge 1/3$ (`CernyContactOptimum.ideal`, `finite_gap`, `CernyHalfPrefix.half`, `CernyWindows.Scene.large_defect`).
2. **Shared-Distribution Equivalence for Subcubic Bounds** ([`Cerny/BlockLaw.lean`](lean/Cerny/BlockLaw.lean), [`Cerny/BlockGame.lean`](lean/Cerny/BlockGame.lean), [`Cerny/BlockClock.lean`](lean/Cerny/BlockClock.lean), [`Cerny/BlockFlow.lean`](lean/Cerny/BlockFlow.lean), [`Cerny/BlockCeiling.lean`](lean/Cerny/BlockCeiling.lean)):
   - $C(n) = o(n^3)$ holds if and only if every strongly connected synchronizing DFA admits a balanced ($r_x = 1$) distribution supported on $\le n+1$ words detecting every nonempty proper subset with probability $\ge 1/n$ and expected length $o(n^2)$—and equivalently under bounded subset size $|B| \le 2k$ with small imbalance $\Theta \le 1/(8k(2k+1))$ (`CernyBlockLaw.shared_iff`, `local_iff`, `partial_rank`).
   - Block-game minimax duality, universal $1/(m-1)$ short-word distribution (`CernyBlockGame.dual`, `universal`), $\mathbb{E}|w| \ge \delta n^2/9$ lower bound on 3-state-per-column automata (`CernyBlockClock.expected_cost`, `optimum_at_n`), max-vs-expected length separation and correction cost $\ge n^2/384$ (`CernyBlockFlow.tradeoff`, `CernyBlockColumns.correction`), and the exact asymptotic minimum-rank ceiling $1/16$ (`CernyBlockCeiling.ceiling`, `CernyBlockSpread.partial_law`).
3. **Fixed-Fraction Compression, Price Limits, and Obstructions** ([`Cerny/FixedDepth.lean`](lean/Cerny/FixedDepth.lean), [`Cerny/Area.lean`](lean/Cerny/Area.lean), [`Cerny/SparseCore.lean`](lean/Cerny/SparseCore.lean), [`Cerny/Delay.lean`](lean/Cerny/Delay.lean), [`Cerny/PriceRank.lean`](lean/Cerny/PriceRank.lean), [`Cerny/Cross.lean`](lean/Cerny/Cross.lean), [`Cerny/Cascade.lean`](lean/Cerny/Cascade.lean), [`Cerny/Sperner.lean`](lean/Cerny/Sperner.lean), [`Cerny/Barrier.lean`](lean/Cerny/Barrier.lean)):
   - Equivalence of $C(n) = o(n^3)$ with fixed-fraction compression (`CernyFixedDepth.fractional_iff`), $n^{3-\theta}$ rate under geometric rank decay (`CernyDepthRate.reset`), and combined merge-independence / disjoint-avoidance bound $\operatorname{rt}(M) \le \sum_{t < \binom{n}{2}} (\min(\alpha_t, \nu_t) - 1)$ (`CernyArea.reset`).
   - Necessary obstructions if $C(n) = o(n^3)$ fails: stable sparse cores (`CernySparseCore.obstruction`), interior price-profile limit $0 < f_0 \le \rho < 1$ (`CernyPriceRank.interior`), vanishing cross-scale overlap and cascade products (`CernyCross.valley`, `CernyCascade.obstruction`), antichain/multi-visit fiber constraints (`CernyProfile.slow_sperner`, `slow_visits`), exact quadratic fixed-fraction delay $\lfloor(n-r+2)^2/4\rfloor - 1$ (`CernyDelay.balanced`), and the $2/27$ area-formula barrier (`CernyBarrier.head_floor`).
4. **Compression-Gap Bottlenecks and Shortest-Word Cuts** ([`Cerny/Bottleneck.lean`](lean/Cerny/Bottleneck.lean), [`Cerny/OrbitSpan.lean`](lean/Cerny/OrbitSpan.lean), [`Cerny/IndependentSpan.lean`](lean/Cerny/IndependentSpan.lean), [`Cerny/Shuttle.lean`](lean/Cerny/Shuttle.lean), [`Cerny/Cuts.lean`](lean/Cerny/Cuts.lean), [`Cerny/Detour.lean`](lean/Cerny/Detour.lean)):
   - $B(M) \le t \iff m_M(t) = 1$, $\operatorname{rt}(M) \le 1 + (n-2)B(M)$, linear-algebraic prepending and span dimension drop (`CernyBottleneck.quadratic`, `CernyOrbitSpan.short_prepend`, `CernyIndependentSpan.dim_le_of_rank`), and a sharp strongly connected infinite family realizing $B(M_{n,2}) = 2n-3$ and $m_{M_{n,\lfloor n/2\rfloor}}(n) = \lfloor n/2\rfloor$ (`CernySharpGap.sharp`, `half`).
   - Exact shortest-word cut distance $j - i$ (`CernyCuts.bridge`) and a 5-state DFA ($\operatorname{rt} = 12$) where every shortest reset word takes a step reducing no pair's merging distance (`CernyDetour.necessary`, `shortest_directed`).
5. **Weighted Preimages, Quadratic Families, and Extension Lengths** ([`Cerny/Canonical.lean`](lean/Cerny/Canonical.lean), [`Cerny/MassExamples.lean`](lean/Cerny/MassExamples.lean), [`Cerny/Layers.lean`](lean/Cerny/Layers.lean), [`Cerny/TwoLayers.lean`](lean/Cerny/TwoLayers.lean), [`Cerny/TwoLayerCycle.lean`](lean/Cerny/TwoLayerCycle.lean), [`Cerny/Extension.lean`](lean/Cerny/Extension.lean)):
   - Pointwise-greatest minimal-deficit ("canonical") weight via $n$-step relaxation, unit-transfer classification/truncation, and a 5-state counterexample needing extra deficit for nondecreasing preimage chains (`CernyMass.canonical_greatest`, `CernyMassExamples.cost_lower`, `one_extra`).
   - $(n-1)^2$ bounds for arbitrary-height mobile unit-residual layers (`CernyLayers.short_reset`, `canonical_high_reset`), cut-crossing two-layer DFAs (`CernyMass.TwoLayers.System.short_reset`), and external-cycle ring-and-chain DFAs covering Kari's 6-state automaton (`CernyBridge.TwoLayerCycle.Family.canonical_reset`, `Kari.short_reset`).
   - Exact worst-case extension length $e(S) \le n + 2$ and ring-prefix equality classification in the standard ring-and-chain family $M(m, k)$ (`CernyBridge.Standard.extension_classification`).

## Artifacts

- **Paper**: [`paper/cerny.typ`](paper/cerny.typ) | [`paper/cerny.pdf`](paper/cerny.pdf)
- **Lean 4 formalization**: [`lean/`](lean/) (root re-export: [`lean/Cerny.lean`](lean/Cerny.lean))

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
