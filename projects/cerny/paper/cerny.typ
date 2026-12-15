// Formalized Reset Threshold Bounds and Subcubic Obstructions for Synchronizing Automata
// Compile with: typst compile cerny.typ cerny.pdf

#set document(
  title: "Formalized Reset Threshold Bounds and Subcubic Obstructions for Synchronizing Automata",
  author: "Takumi Kuroda",
)

#set page(
  paper: "a4",
  margin: (x: 21mm, y: 20mm),
  numbering: "1",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(100))
      #h(1fr)
      _Formalized Reset Threshold Bounds and Subcubic Obstructions for Synchronizing Automata_
      #h(1fr)
    ]
  },
)

#set text(
  font: ("New Computer Modern", "Libertinus Serif", "Georgia"),
  size: 9.6pt,
  lang: "en",
)

#set par(
  justify: true,
  leading: 0.56em,
  first-line-indent: (amount: 1.1em, all: false),
)

#let thm-counter = counter("thm")

#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(0.95em, weak: true)
  block(breakable: false)[
    #set text(size: 11.2pt, weight: "bold")
    #it
  ]
  v(0.35em, weak: true)
}

#set math.equation(numbering: "(1)")
#show math.equation: set block(spacing: 0.6em)

#let thm-box(kind, title: none, body) = {
  thm-counter.step()
  v(0.4em, weak: true)
  block(
    width: 100%,
    inset: (left: 7pt, y: 2.5pt),
    stroke: (left: 1.5pt + luma(180)),
  )[
    #context {
      let sec = counter(heading).get().first()
      let num = thm-counter.get().first()
      strong[#kind #sec.#num]
      if title != none [ (#title)]
      strong[.]
    }
    #h(0.3em)
    #emph(body)
  ]
  v(0.4em, weak: true)
}

#let theorem(title: none, body) = thm-box("Theorem", title: title, body)
#let proposition(title: none, body) = thm-box("Proposition", title: title, body)

#let one(cond) = $bold(1)_(#cond)$
#let Move = math.op("Move")
#let rk = math.op("rk")
#let rt = math.op("rt")

#align(center)[
  #set text(hyphenate: false)
  #text(size: 13.8pt, weight: "bold")[
    Formalized Reset Threshold Bounds and Subcubic Obstructions\
    for Synchronizing Automata
  ]
  #v(0.45em)
  #text(size: 9.8pt)[Takumi Kuroda]
  #v(0.15em)
  #text(size: 8.6pt, fill: luma(90))[Lean 4.36.0 / Mathlib Formalization Archive (`vive-math/projects/cerny`)]
]

#v(0.45em)

#pad(x: 1.0em)[
  #set text(size: 8.8pt)
  #align(center)[#strong[Abstract]]
  #v(0.2em)
  This note summarizes a 210-module Lean 4 formalization on reset thresholds of synchronizing deterministic finite automata (DFAs). We establish: (1) a uniform cubic upper bound $(109777747 \/ 10^9 + epsilon) n^3$ (hence $100 |w| < 11 n^3$ and $9 |w| < n^3$) together with an explicit finite $(749 \/ 5832 + 21 \/ J) n^3$ bound, minimax optimality of the two-line estimate, and a $7 \/ 64$ bound for core defect $c >= 1 \/ 3$; (2) a three-way equivalence characterizing $C(n) = o(n^3)$ via balanced word distributions with subset-detection probability $>= 1 \/ n$ and expected length $o(n^2)$, alongside block-game duality and sharp family bounds; (3) fixed-fraction compression equivalences, price-profile limits ($0 < f_0 <= rho < 1$), sparse-core, antichain, and overlap obstructions, and a $2 \/ 27$ area-formula barrier; (4) compression-gap bottleneck bounds, linear-algebraic span bounds, a sharp infinite family realizing $B(M) = 2n - 3$, and a 5-state cut-detour counterexample; and (5) canonical minimal-deficit weights, quadratic $(n-1)^2$ bounds for multi-layer and two-layer families (including Kari's DFA), and an exact $n+2$ extension-length classification. Every numbered result is verified in Lean 4.36.0 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`. Both $C(n) = o(n^3)$ and $(n-1)^2$ remain open in general; literature novelty is unchecked.
]

#v(0.35em)

= Preliminaries and Overview

Let $M = (Q, Sigma, delta)$ be a DFA with finite state set $Q$, $n = |Q|$, and arbitrary alphabet $Sigma$ (restricted to finite $Sigma$ only for canonical-weight constructions and to $|Sigma| = 2$ for explicit two-letter families). Words act on the right, $q dot (u a) = (q dot u) dot a$, with image $S w = {q dot w : q in S}$, preimage $w^(-1) S = {q : q dot w in S}$, and _rank_ $rk(w) = |Q w|$. A _reset word_ has $rk(w) = 1$; the _reset threshold_ $rt(M)$ is the minimum length of a reset word, and $C(n)$ denotes the maximum of $rt(M)$ over synchronizing $n$-state DFAs. The _Černý conjecture_ #link(<ref-cerny1964>)[[2]] asks whether $C(n) <= (n-1)^2$; see #link(<ref-volkov>)[[9]] for a survey.

#figure(
  {
    set text(size: 7.9pt)
    table(
      columns: (auto, 1.55fr, auto, 1.35fr),
      stroke: (x: none, y: 0.5pt + luma(160)),
      inset: 3pt,
      align: (left, left, left, left),
      table.header([*Result*], [*Statement*], [*Module*], [*Declaration*]),
      [Thm. 2.1--2.2], [Uniform $(109777747 \/ 10^9 + epsilon)n^3$, $< 11 \/ 100$, $< 1 \/ 9$, and finite $749 \/ 5832$ bounds], [`Cerny.Cubic`], [`CernyCubic.uniform`, `eleven_hundredths`, `explicit_bound`],
      [Prop. 2.3], [Two-line minimax $F_* approx 0.109777343$; $7 \/ 64$ bound for defect $c >= 1 \/ 3$], [`Cerny.ContactOptimum`, `HalfPrice`], [`CernyContactOptimum.ideal`, `Scene.large_defect`],
      [Thm. 3.1], [Equivalence of $C(n) = o(n^3)$ with balanced $1 \/ n$-detecting distributions of $bb(E)|w| = o(n^2)$], [`Cerny.BlockLaw`], [`CernyBlockLaw.shared_iff`, `local_iff`, `partial_rank`],
      [Prop. 3.2], [Block-game duality; $Omega(n^2)$ cost, max/expected gap, and $1 \/ 16$ rank ceiling], [`Cerny.BlockGame`, `BlockCeiling`], [`CernyBlockGame.dual`, `CernyBlockCeiling.ceiling`],
      [Thm. 4.1], [Fixed-fraction equivalence, $n^(3-theta)$ rate, and $(alpha_t, nu_t)$ area bound], [`Cerny.FixedDepth`, `DepthRate`, `Area`], [`CernyFixedDepth.fractional_iff`, `CernyArea.reset`],
      [Prop. 4.2], [Sparse-core necessity, quadratic delay $floor((n-r+2)^2 \/ 4)-1$, route criteria], [`Cerny.SparseCore`, `Delay`, `Thin`], [`CernySparseCore.obstruction`, `CernyDelay.balanced`],
      [Thm. 4.3], [Price limit $0 < f_0 <= rho < 1$, overlap/cascade/antichain obstructions, $2 \/ 27$ barrier], [`Cerny.PriceRank`, `Cross`, `Sperner`, `Barrier`], [`CernyPriceRank.interior`, `CernyProfile.slow_sperner`],
      [Thm. 5.1--5.2], [$B(M) <= t <=> m_M(t)=1$, span dimension drop, sharp $B(M_(n,2))=2n-3$], [`Cerny.Bottleneck`, `Shuttle`], [`CernyBottleneck.quadratic`, `CernySharpGap.sharp`],
      [Prop. 5.3], [Cut-bridge distance $j - i$ and 5-state detour counterexample ($rt=12$ vs. $13$)], [`Cerny.Cuts`, `Detour`], [`CernyCuts.bridge`, `CernyDetour.necessary`],
      [Thm. 6.1--6.4], [Canonical weight, 5-state deficit counterexample, $(n-1)^2$ families, $e(S) <= n+2$], [`Cerny.Canonical`, `Layers`, `TwoLayerCycle`, `Extension`], [`canonical_greatest`, `canonical_high_reset`, `canonical_reset`, `extension_classification`],
    )
  },
  caption: [Main formalized theorems and their Lean 4 declarations under `projects/cerny/lean/Cerny/`.],
) <tab-results>

= Uniform Cubic Upper Bound and Coefficient Analysis

Following the Frankl--Pin cubic bound #link(<ref-frankl>)[[4]], #link(<ref-pin>)[[7]] and building on merge-graph degree comparison #link(<ref-hong>)[[5]] and whole-block counting #link(<ref-borisov>)[[1]], we strengthen our uniform cubic bound from $9 \/ 70 approx 0.12857$ first to $749 \/ 5832 approx 0.12843$ (explicit finite version) and then to $109777747 \/ 10^9 approx 0.10978$ (strictly below $11 \/ 100$ and $1 \/ 9$).

#theorem(title: "Uniform Cubic Bound")[
  For every real $epsilon > 0$, there exists $N in bb(N)$ (independent of $Sigma$ and $delta$) such that every synchronizing $n$-state DFA with $n >= N$ admits a reset word $w$ of length
  $ |w| <= (109777747 / 10^9 + epsilon) n^3. $
  In particular, for all sufficiently large $n$, every synchronizing $n$-state DFA admits a reset word satisfying $100 |w| < 11 n^3$ (and hence $9 |w| < n^3$) (`CernyCubic.uniform`, `eleven_hundredths`, `one_ninth`).
]

#theorem(title: "Explicit Finite 749/5832 Bound")[
  For every integer $J >= 100$ and every synchronizing $n$-state DFA with $n >= max(J, J dot "threshold"(J))$, there exists a reset word $w$ of length $|w| <= (749 \/ 5832 + 21 \/ J) n^3$ (`CernyCubic.explicit_bound`, via `CernyBlockRefinement.time_le`).
]

*Proof outline.* In a strongly connected DFA, choose a stable core $X = Q v$ of size $m$ and defect $c = 1 - m \/ n$. Counting shortest-path pairs per fiber via bipartite-complement cuts (`Cerny.FibreCuts`, `FibreTotal`, `FibreTime`) bounds merge time by $L \/ n^2 <= c^2 \/ 2 + ((1+c) \/ 2) p$ while $2 |S| \/ n + p <= 1 - c$ (`CernyDegree.disparity`). Rescaling time as $y = (L \/ n^2 - H) \/ Z$ with $H = c^2 \/ 2$, $Z = 1 - c^2$, an independent set $S$ has fraction $alpha = |S| \/ m <= 1 \/ 2 - y$ (`CernyWindows.Scene.model`), giving cubic coefficient at most $(1-c)(g H + Z A)$ for suffix rank ratio $g$ and area upper bound $A$. When $alpha > 1 \/ 3$, neighborhood-avoiding prefixes (`Cerny.Holes`) yield return maps whose image fraction $R$ and multi-preimage fraction $B$ satisfy the sharp integer-fiber bound $alpha <= 1 - 2b + (3b - 1)(R + B)$ for $b = 1 \/ 2 - y in [1 \/ 3, 1 \/ 2]$ (`CernyOccupancy.averaged_sharp`). Combining upper bounds on $B$ in the early regime with lower bounds in the late regime (`CernyBudget.Inputs.combined_area`), we verify $c < 1 \/ 3$ by kernel-checked rational interval partitions (`Cerny.Certificate`, 2,422 leaves; `Cerny.CornerTable`, 129 intervals) without any external proof checker. For $c >= 1 \/ 3$, common-neighborhood counting (`Cerny.Contact`, `CernyWindows.Scene.three_plus`) gives $3 alpha + 2(y - d) - (1 - g) <= 1$, yielding $109777747 \/ 10^9$. Finally, mapping $Q$ into the unique sink strongly connected component reduces arbitrary synchronizing DFAs to the strongly connected case (`CernyCubic.general`).

#proposition(title: "Minimax Limit of Two-Line Bounds and Half-Rank Compression")[
  + For $1 \/ 3 <= c <= 1 \/ 2$, $0 <= g <= 1$, and $b = d + (1-g) \/ 2$ ($d = H \/ Z$), integrating $min(1 \/ 2 - y, (1 - 2(y-b)) \/ 3)$ over width $w$ yields minimax optimum $F_* in (0.109777343295063, 0.109777343295064)$ uniquely at $g = 1$ and $c_* in (0.473687521678, 0.473687521679)$ (`CernyContactOptimum.ideal`, `Peak.minimax`), with finite-state gap $F_* - F(c, g, w_*) >= 1 \/ (120000 n^8) + (1-g) \/ 125$ (`finite_gap`; boundary stability in `CernyWindows.Scene.boundary`).
  + For any synchronizing $n$-state DFA ($n >= 2$) and word $v$, alternating suffix drops with one-point prefix avoidance (cf. #link(<ref-szykula>)[[8]]) yields a word $z$ with $2 |Q z| <= n$ and $16 |z| <= 16 n |v| + n(2|Q v| - n + 5)^2 + 16 n^2$ (`CernyHalfPrefix.half`). On a stable core with $c >= 1 \/ 3$, this improves the main term to at most $7 \/ 64 = 0.109375$ (`CernyWindows.Scene.large_defect`). Auxiliary small-defect bounds appear in `Cerny.Warm` and `Cerny.JointTail`.
]

= Shared-Distribution Equivalence for Subcubic Reset Thresholds

For a finitely supported distribution $mu$ on $Sigma^*$, define the expected incoming mass $r_x = bb(E)_mu |w^(-1){x}|$ and total imbalance $Theta = sum_(x in Q) |r_x - 1|$ (so $Theta = 0$ means the average transition matrix is doubly stochastic). We say $w$ _detects_ $B subset.eq Q$ if $|w^(-1) B| != |B|$.

#theorem(title: "Subcubic Equivalence via Shared Word Distributions")[
  The following are equivalent uniformly over synchronizing $n$-state DFAs (`CernyBlockLaw.shared_iff`, `local_iff`):
  + $C(n) = o(n^3)$.
  + Every strongly connected synchronizing DFA admits a distribution $mu$ supported on at most $n + 1$ words with $r_x = 1$ for all $x in Q$, $Pr_mu (|w^(-1) B| != |B|) >= 1 \/ n$ for every nonempty proper $B subset.neq Q$, and $bb(E)_mu |w| = o(n^2)$.
  + For every fixed integer $k >= 1$, every strongly connected synchronizing DFA admits a finitely supported distribution $mu$ with $Theta <= 1 \/ (8k(2k+1))$, $Pr_mu (|w^(-1) B| != |B|) >= 1 \/ n$ for all nonempty proper $B$ with $|B| <= 2k$, and $bb(E)_mu |w| = o_k (n^2)$.
  Quantitatively, any distribution $mu$ satisfying the conditions of (3) with $tau = bb(E)_mu |w|$ yields a word $z$ with $rk(z) <= 1 + n \/ k$ and $|z| <= (4k+1)n(4k tau + 1)$ (`CernyBlockLaw.partial_rank`; converse barrier in `obstacle`, `reset_lower`).
]

*Proof outline.* (1) $==>$ (2) takes a reset word $u$ followed by paths $v_y$ of length $< n$, placing mass $1 - 1 \/ n$ on the empty word and $1 \/ n^2$ on each $u v_y$ (`reset_law`). (3) $==>$ (1) minimizes $|z| + L(n H^2 - E_h (z))$ where $h = 2k$, $H = h + 1$, $a_p = |z^(-1){p}|$, and $E_h (z) = sum_p (H - a_p)_+^2$ (`CernyBlockDrift.change`), finishes the remaining $<= n \/ k$ states via pairwise merges of length $<= binom(n, 2)$, and reduces general DFAs to their sink SCC (`CernyFixedReduction.reduction`).

#proposition(title: "Block Games, Quadratic Costs, and the 1/16 Rank Ceiling")[
  + *Block-game duality* (`CernyBlockGame.dual`, `universal`): For a fixed core $X = Q v$ ($m = |X| >= 2$), a length-$<= t$ distribution breaking every fiber $v^(-1){p}$ with probability $>= delta$ exists iff every nonnegative weight $(a_p)$ admits a word of length $<= t$ with $sum_(p in J(w)) a_p >= delta sum_p a_p$. For strongly connected synchronizing DFAs, $t = n - 1$ always achieves $delta = 1 \/ (m-1)$ (`CernyBlockBasis.arbitrary`).
  + *3-state-per-column lower bound* (`CernyBlockClock.expected_cost`, `attain`, `optimum_at_n`): In a strongly connected $3m$-state two-letter family, breaking every fiber of $v = b$ with probability $>= delta$ requires $bb(E)|w| >= delta m^2 = delta n^2 \/ 9$, and the maximum common probability at length $<= n$ is exactly $2 \/ m$.
  + *Max vs. expected length & correction cost* (`CernyBlockFlow.tradeoff`, `attainable`, `CernyBlockColumns.correction`): Extending each column to 4 states ($n = 4m$, $m >= 8$), any distribution meeting the $k = 3$ condition of Theorem 3.1(3) satisfies $Pr(|w| > n^2 \/ 32) > 0$ and $bb(E)|w| >= n \/ 24$, while a balanced global distribution achieves $bb(E)|w| <= 3n \/ 16 + 1$. Appending an independent correction distribution $V$ to a short ($<= n-1$) size-$<= 4$ detector $U$ to achieve $Theta <= 1 \/ 168$ requires $bb(E)|U| + bb(E)|V| >= n^2 \/ 384$.
  + *Minimum-rank ceiling $1 \/ 16$* (`CernyBlockCeiling.ceiling`, `CernyBlockSpread.partial_law`): On the same $4m$-state family, every balanced global detector places positive probability on a word of rank $<= n \/ 16 + 1$; conversely, when $16 | n$ and $1 <= d <= n \/ 16$, a balanced global detector achieves minimum rank $>= n \/ 16 - d + 1$ with $bb(E)|w| <= 3n^2 \/ (128 d)$.
]

= Fixed-Fraction Compression, Price Limits, and Obstructions

We formalize equivalent formulations of $C(n) = o(n^3)$ and structural obstructions that must occur if $C(n) = o(n^3)$ fails.

#theorem(title: "Fixed-Fraction Compression and Combined Area Bound")[
  + $C(n) = o(n^3)$ holds iff for every integer $k >= 1$, every sufficiently large synchronizing $n$-state DFA admits a word $w$ of length $o_k (n^3)$ with $rk(w) <= 1 + n \/ k$ (`CernyFixedDepth.fractional_iff`, `small_iff`, `linear_iff`). If $R(v_i) <= n \/ r^i$ is achieved in length $<= A b^i n^2$ whenever $n >= N d^i$ ($r > 1, b, d >= 1$), then $rt(M) <= (A \/ N + 1 \/ 2) r N^theta n^(3 - theta)$ with $theta = log_s r$, $s = max(b r, d)$ (`CernyDepthRate.reset`).
  + Let $alpha_t$ be the independence number of the merge graph $G_t$ and $nu_t$ the maximum number of pairwise disjoint subsets unavoidable by all words of length $<= t$. Then $rt(M) <= sum_(t=0)^(binom(n,2)-1) (min(alpha_t, nu_t) - 1)$ (`CernyArea.reset`, `subcubic`).
]

#proposition(title: "Sparse-Core Necessity, Quadratic Delay, and Route Criteria")[
  + *Sparse-core obstruction* (`CernySparseCore.obstruction`, `CernyFixedReduction.general_obstruction`): Using weighted arbitrary-step growth (`CernyWeightedGrowth.drop_set`, `CernyRankWindows.alternative`; cf. `CernyCliqueGrowth.linear_degree`, `CernyRankClock.subcubic`), if $C(n) = o(n^3)$ fails then there exist fixed $j, a >= 1$ such that for every $b >= 1$, arbitrarily large strongly connected DFAs have $rt(M) > n^3 \/ j$ and a stable minimum-rank core $X = Q v$ ($|X| > n \/ j$) whose merge graph satisfies $Delta(G_X (floor(n^2 \/ a))) < n \/ b$. Covering merge routes by $O(n)$ short stars (`CernyStarCover.general`), bounded-excess block images (`CernyDomains.subcubic`), or thin outside pairs (`CernyThin.subcubic`) rules out this obstruction.
  + *Exact quadratic fixed-fraction delay* (`CernyDelay.exact_rank`, `balanced`, `unbounded_routes`, `CernyDelayDomains.failure`, `thin`): For every $1 <= r <= n - 2$, a strongly connected two-letter $n$-state DFA has shortest rank-$<= r$ word of exact length $floor((n - r + 2)^2 \/ 4) - 1$, refuting constant-image route covering while satisfying the thin-outside criterion.
]

#theorem(title: "Price-Profile Limits, Antichains, and Area-Formula Barrier")[
  Set $V(q) = min_w (q |w| + n^2 rk(w))$ (`CernyScale`).
  + *Price limits and interior rank boundary* (`CernyPriceLimit.extract`, `characterization`, `CernyPriceRank.threshold`, `interior`): $C(n) = o(n^3)$ fails iff some sequence of strongly connected synchronizing DFAs has normalized limit $f_i = lim V(2^i) \/ n^3$ with $0 < f_0 <= rho := sup_i f_i < 1$, where $rho$ is the exact infimum of rank ratios reachable in $o(n^3)$ steps. Under the improvement operator $(cal(T)_d b)_i = min(b_i, (b_(i+1) - d_i)_+)$, divergence $sum d_i = infinity$ forces $f = 0$ (`CernyPriceIteration.no_positive`, `harmonic`).
  + *Cross-scale overlap and cascade obstructions* (`CernyOverlay.upper`, `CernyCross.valley`, `subcubic`, `CernyCascade.keep`, `obstruction`, `subcubic`): Along any slow sequence, forward-image/backward-fiber pair overlap decays faster than $c \/ (2^i (i+1)) dot n$ at arbitrarily large scales $i$, and arbitrary-order products of up to $floor(2^i \/ p)$ optimal words from scales $L <= i < L + H$ with $A n^2$ inserted letters decrease rank by $o(n)$.
  + *Antichain and trace obstructions* (`CernyProfile.slow_sperner`, `slow_visits`, `CernyTrace.overlap`, `CernyTraceDrop.budget`, `CernyFootprint.trade`, `CernyTraceFamily.obstruction`): If every reset word of a strongly connected DFA has length $>= n^3 \/ K$, then some word $w$ and set $R$ ($|R| >= n \/ (24K)$, $1 <= |B_q| <= 12K$ for $q in R$) make ${u^(-1) B_q : |u| <= T}$ an antichain (and visit-count vectors incomparable) whenever $4K(T+n) <= n^2$ and $(12 K r)^2 dot 96 K^2 (1 + 108 K)^3 (T + n) < n^2$. Without antichains, any $B$ with $|B| <= k$ can either be avoided or used to drop rank by $r$ within length $(r+1)^k (|v| + n)$.
  + *Area-formula barrier* (`CernyBarrier.head_floor`, `sequence`, `no_exceptions`, `CernyOutside.obstruction`): In the cubic cost template $F(c, g, A) = (1-c)(g c^2 \/ 2 + (1-c^2) A)$, setting $A = 0$ still leaves $max_c F(c, g, 0) = 2g \/ 27$ at $c = 2 \/ 3$ ($2 \/ 27$ at $g = 1$), matched combinatorially by a transversal pair sequence of length $2m(m-1)$ on $n = 3m$ points without block exceptions.
]

= Compression-Gap Bottlenecks and Shortest-Word Cuts

For a word $w$, let $g(w)$ be its maximum gap between consecutive strict rank drops (`CernyBottleneck.gap`). Define $B(M) = min_(rk(w)=1) g(w)$ and $m_M (t) = min_(g(w) <= t) rk(w)$.

#theorem(title: "Bottleneck Equivalence, Span Dimension Drop, and Periodic Gaps")[
  + $B(M) <= t <=> m_M (t) = 1$, and $rt(M) <= 1 + (n-2) B(M)$ for $n >= 2$; in particular $B(M) <= 2n - 3$ implies $rt(M) <= 2n^2 - 7n + 7$ (`CernyBottleneck.B_le_iff_m`, `reset_bound`, `quadratic`).
  + If $|S| = rk(v) = r >= 2$ in a synchronizing DFA, some $w$ of length $<= n - r + 1$ satisfies $|S w v| < r$ (`CernyOrbitSpan.short_prepend`, giving $m_M (2(n-r)+1) < r$ when $|v| <= n - r$). Letting $V_t <= bb(Q)^Q$ be the span of indicator vectors of $r$-element independent sets of $G_t$, if $V_t$ is nonempty for $t >= |v|$ then $dim V_t + (t - |v|) <= n - r + 1$, so at $t = |v| + n - r$ at most one $r$-element independent set survives (`CernyIndependentSpan.dim_le_of_rank`, `unique_of_rank`).
  + If $S v subset.eq S$ for $S = Q u$, then $g(u v^j) <= max(g(u v), |v|)$ (`CernyPeriodicGap.gap_append_powers`).
]

#theorem(title: "Sharp Infinite Bottleneck Family")[
  For $2 <= k < n$ on $Q = {0, dots, n-1}$, let $A$ send $x mapsto x + 1$ ($x < n-1$) and $n-1 mapsto n - k - 1$, and let $B$ send $x mapsto x - 1$ ($x > 0$) and $0 mapsto k - 1$. Then $M_(n,k)$ is strongly connected and synchronizing with $D = 2(n - k) + 1$,
  $ B(M_(n,k)) = D, quad m_(M_(n,k)) (t) = cases(k & "if" 1 <= t < D, 1 & "if" t >= D), quad rt(M_(n,k)) = (n - k) + (k - 1) D. $
  In particular, $B(M_(n,2)) = 2n - 3$ ($n >= 3$) and $m_(M_(n, floor(n \/ 2))) (n) = floor(n \/ 2)$ ($n >= 4$) (`CernySharpGap.bottleneck`, `min_rank`, `optimal`, `sharp`, `half`).
]

#proposition(title: "Shortest-Word Cuts and Pair-Distance Detour")[
  + For a shortest reset word $w$ of length $L$ mapping $Q$ to $q$, let $X_i = Q w_[0..i)$ and $B_j = (w_[j..L))^(-1){q}$. For $0 <= i <= j <= L$, $min{|u| : X_i u subset.eq B_j} = j - i$, and every $S$ with $X_i subset.eq S subset.eq B_i$ has merging distance $L - i$ (`CernyCuts.bridge`, `remaining`, `position_unique`).
  + On $Q = {0,1,2,3,4}$ with $A = (4,3,1,0,2)$ and $B = (2,1,4,3,2)$, we have $rt(M) = 12$ (`BAABBAABAAAB`), yet every length-12 reset word must apply $B$ to ${1,2,3}$, mapping it to ${1,3,4}$ without decreasing the merging distance of any pair. Restricting to steps that decrease at least one pair's merging distance raises the minimum reset length to $13$ (`CernyDetour.detour`, `necessary`, `shortest`, `shortest_directed`).
]

= Weighted Preimages, Quadratic Families, and Extension Lengths

For $p : Q -> bb(N)_(>0)$, define $mu_p (S) = sum_(x in S) p(x)$, incoming mass $I_f (p, y) = sum_(f(x)=y) p(x)$, deficit $D_f (p) = sum_y max(0, p(y) - I_f (p, y))$, and hole count $h_f = |Q without f(Q)|$. Call $p$ _good_ if $p(y) <= max(1, I_f (p, y))$ for all $f, y$ (equivalently $D_f (p) = h_f$ for all $f$, `CernyMass.good_iff_minimal`). Write $Move(p, f, s, r)$ when $I_f (p, y) + one(y=r) = p(y) + one(y=s)$, giving $mu_p (f^(-1) S) - mu_p (S) = one(s in S) - one(r in S)$.

#theorem(title: "Canonical Weights, Truncation, and 5-State Deficit Counterexample")[
  + If $Sigma$ is finite, $M$ is strongly connected, and $H = sum_f h_f > 0$, then every good weight satisfies $p <= 1 + H$, and iterating $R(q)(y) = min({q(y)} union {max(1, I_f (q, y)) : f in Sigma})$ for $n$ rounds from $p_0 equiv 1 + H$ yields the pointwise-greatest good weight (`CernyMass.Good.height`, `canonical_good`, `canonical_greatest`). Truncation $p^((k)) = min(k, p)$ preserves goodness and unit-transfer structure (`Move.perm`, `Move.merge`, `Move.cap_merge`).
  + On $Q = {0,1,2,3,4}$ with $A = (4,3,0,3,2)$ and $B = (1,3,0,2,3)$, we have $rt(M) = 10$, the only good weights are $(1,1,1,1,1)$ and $(1,1,1,2,1)$ (total deficit $2$), neither admits a nondecreasing preimage chain for any reset word, while $p' = (1,1,2,2,1)$ (total deficit $3$) makes `BABAAABABA` nondecreasing (`CernyMassExamples.shortest`, `cost_lower`, `one_extra`).
]

#theorem(title: "Quadratic Bound for Arbitrary-Height Mobile Layers")[
  Let $M$ be a strongly connected $n$-state DFA ($n >= 2$) with positive weight $p$ having unit residual (`Move` for every letter) and independently mobile layers $L_i = p^(-1)(i)$, and let $h$ be the maximum weight of a duplicate state across non-bijective letters. If $h >= 3$ (with $|L_1| >= 2$ or $M$ synchronizing when $h = 3$), or $h = 2$ with a $B_2$ or $P_1$ letter, then $rt(M) <= (n-1)^2$ (`CernyLayers.short_reset`). In particular, over a finite alphabet where every letter has $<= 1$ hole (at least one having a hole), if the canonical weight has independently mobile layers and $max p >= 3$, then $M$ is synchronizing with $rt(M) <= (n-1)^2$ (`CernyLayers.canonical_high_reset`).
]

#theorem(title: "Two-Layer Cut-Crossing and External-Cycle Bounds")[
  Let $Q = R union.sq H$ with $|R| = m >= 3$, $|H| = k >= 1$, $p|_R equiv 1$, $p|_H equiv 2$, where every letter either maps $R -> R$ or merges a unique pair $D subset.eq R$ into $H$, satisfies $I_a (p, y) = 2$ on $H$, and every $y in H$ is reachable from $R$.
  + *Cut-crossing* (`CernyMass.TwoLayers.System.short_reset`): If every nonempty proper $P subset.neq R$ admits a word $w$ of length $<= m - 1$ with $Move(p, f_w, s, r)$ for some $s in P, r in R without P$, then $rt(M) <= (n-1)^2 - (m-2)$.
  + *Ring-and-chain with external cycles* (`CernyBridge.TwoLayerCycle.Family.sync_iff_reachable`, `canonical_reset`, `Kari.short_reset`): If $R = bb(Z) \/ m bb(Z)$, letter $A$ rotates $R$ and permutes $H$, branching letters $B$ map $D_B -> c_1 -> dots -> c_(L_B) -> s_B$ with hole $r_B$ and permute $H without {c_i}$, and every $D_B$ hits every coset of $angle.l r_B - s_B angle.r$, then $M$ is synchronizing iff $H$ is reachable from $R$, in which case $rt(M) <= (n-1)^2$ via a reset word with step-by-step nondecreasing canonical weight (when $Sigma$ is finite). This covers Kari's 6-state DFA #link(<ref-kari>)[[6]] (`Kari.short_reset`, bound $25$).
]

#theorem(title: "Exact Extension-Length Classification")[
  In the standard ring-and-chain family $M(m, k)$ ($m >= 3, k >= 1$, unifying $C_4$ #link(<ref-cerny1964>)[[2]], $"CPR"_4$ #link(<ref-cerny1971>)[[3]], and $M(3,2)$ of exact reset thresholds $9, 9, 15$; `CernyFour`, `CernyFive`, `Cerny.lean`), every nonempty proper subset $S subset.neq Q$ satisfies $e(S) := min{|w| : |w^(-1) S| > |S|} <= n + 2$, with equality iff $S = R union {z_1, dots, z_t}$ for some $0 <= t < k$ (`CernyBridge.Standard.extension_classification`).
]

= Formalization Structure and Verification

The self-contained Lake package in `projects/cerny/lean/` contains *210 modules* (about 44.7k lines) pinned to Lean `v4.36.0` and Mathlib `v4.36.0`. All modules are re-exported by `Cerny.lean`, compile with `lake build` with zero `sorry`, and depend solely on `propext`, `Classical.choice`, and `Quot.sound`.

#figure(
  {
    set text(size: 8.3pt)
    table(
      columns: (auto, auto, 1fr),
      stroke: (x: none, y: 0.5pt + luma(160)),
      inset: 3.5pt,
      align: (left, right, left),
      table.header([*Group*], [*Files*], [*Key Entry Modules (`Cerny.*`)*]),
      [Root integration], [1], [`Cerny.lean` (re-exports all groups; verifies $C_4$, $"CPR"_4$, $M(3,2)$)],
      [Cubic bound & certificates], [129], [`Cubic`, `Criterion`, `Certificate`, `CornerTable`, `ContactOptimum`, `ContactStability`, `HalfPrice`, `BlockRefinement`, `Warm`, `JointTail`],
      [Shared-distribution games], [12], [`BlockLaw`, `BlockGame`, `BlockClock`, `BlockRate`, `BlockFlow`, `BlockColumns`, `BlockSpread`, `BlockCeiling`, `RandomBlocks`, `BlockBasis`, `BlockDrift`, `BlockTail`],
      [Fixed-fraction & obstructions], [39], [`FixedDepth`, `DepthRate`, `Area`, `WeightedGrowth`, `RankClock`, `RankWindows`, `SparseCore`, `Delay`, `Domains`, `Thin`, `Sandwich`, `Coupled`, `Sperner`, `Trace`, `TraceDrop`, `Footprint`, `PriceLimit`, `PriceRank`, `PriceIteration`, `Overlay`, `Cross`, `Cascade`, `Barrier`, `Outside`, `CliqueGrowth`],
      [Bottlenecks & cuts], [8], [`Bottleneck`, `OrbitSpan`, `IndependentSpan`, `PeriodicGap`, `SharpGap`, `Shuttle`, `Cuts`, `Detour`],
      [Weighted & structured families], [21], [`Mass`, `Canonical`, `MassExamples`, `Layers`, `TwoLayers`, `TwoLayerCycle`, `Weighted`, `Standard`, `Extension`, `Four`, `Five`],
    )
  },
  caption: [Organization of the 210 Lean 4 modules in `projects/cerny/lean/`.],
)

Reproduce the build, axiom audit, and PDF from the repository root:
```sh
cd projects/cerny/lean && lake build
lake env lean --stdin <<'EOF'
import Cerny
#print axioms CernyCubic.uniform
#print axioms CernyBlockLaw.shared_iff
#print axioms CernyPriceRank.interior
#print axioms CernySharpGap.sharp
#print axioms CernyLayers.canonical_high_reset
#print axioms CernyBridge.TwoLayerCycle.Family.canonical_reset
#print axioms CernyBridge.Standard.extension_classification
EOF
cd ../paper && typst compile cerny.typ cerny.pdf
```

#heading(numbering: none)[References]

#set par(first-line-indent: 0pt, hanging-indent: 1.8em)
#set text(size: 8.6pt)

\[1\] A. Borisov, _Breaking the $7 \/ 48 thin n^3$ Barrier for Synchronizing Automata_, Hexagon Math preprint `2611.00932v1`, 2026. <ref-borisov>

\[2\] J. Černý, _Poznámka k homogénnym experimentom s konečnými automatmi_, Mat.-Fyz. Časopis SAV *14* (1964), 208--216. <ref-cerny1964>

\[3\] J. Černý, A. Pirická, and B. Rosenauerová, _On directable automata_, Kybernetika *7* (1971), 289--298. <ref-cerny1971>

\[4\] P. Frankl, _An extremal problem for two families of sets_, European J. Combin. *3* (1982), 125--127. <ref-frankl>

\[5\] S. Hong, _A uniform $7 \/ 48$ cubic upper bound for reset thresholds_, Hexagon Math preprint `2611.00506v1`, 2026. <ref-hong>

\[6\] J. Kari, _A counter example to a conjecture concerning synchronizing words in finite automata_, Bull. EATCS *73* (2001), 146. <ref-kari>

\[7\] J.-E. Pin, _On two combinatorial problems arising from automata theory_, Ann. Discrete Math. *17* (1983), 535--548. <ref-pin>

\[8\] M. Szykuła, _Synchronizing Automata: Open Problems_, arXiv:`2608.24245`, 2026. <ref-szykula>

\[9\] M. V. Volkov, _Synchronization of finite automata_, Russian Math. Surveys *77* (2022), no. 5, 819--891. <ref-volkov>
