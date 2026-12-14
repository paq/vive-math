// Formalized Reset Threshold Bounds for Synchronizing Automata
// Compile with: typst compile cerny.typ cerny.pdf

#set document(
  title: "Formalized Reset Threshold Bounds for Synchronizing Automata: A Uniform (9/70 + ε)n³ Bound and Weighted Preimage Methods",
  author: "Takumi Kuroda",
)

#set page(
  paper: "a4",
  margin: (x: 24mm, y: 24mm),
  numbering: "1",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(100))
      #h(1fr)
      _Formalized Reset Threshold Bounds for Synchronizing Automata_
      #h(1fr)
    ]
  },
)

#set text(
  font: ("New Computer Modern", "Libertinus Serif", "Georgia"),
  size: 10pt,
  lang: "en",
)

#set par(
  justify: true,
  leading: 0.62em,
  first-line-indent: (amount: 1.2em, all: false),
)

// Shared per-section theorem counter
#let thm-counter = counter("thm")

#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(1.1em, weak: true)
  block(breakable: false)[
    #set text(size: 12pt, weight: "bold")
    #it
  ]
  v(0.45em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.85em, weak: true)
  block(breakable: false)[
    #set text(size: 10.5pt, weight: "bold")
    #it
  ]
  v(0.3em, weak: true)
}

#set math.equation(numbering: "(1)")
#show math.equation: set block(spacing: 0.75em)

#let thm-box(kind, title: none, body) = {
  thm-counter.step()
  v(0.55em, weak: true)
  block(
    width: 100%,
    inset: (left: 8pt, y: 3pt),
    stroke: (left: 1.5pt + luma(180)),
  )[
    #context {
      let sec = counter(heading).get().first()
      let num = thm-counter.get().first()
      strong[#kind #sec.#num]
      if title != none [ (#title)]
      strong[.]
    }
    #h(0.35em)
    #emph(body)
  ]
  v(0.55em, weak: true)
}

#let theorem(title: none, body) = thm-box("Theorem", title: title, body)
#let proposition(title: none, body) = thm-box("Proposition", title: title, body)
#let lemma(title: none, body) = thm-box("Lemma", title: title, body)
#let remark(title: none, body) = {
  v(0.45em, weak: true)
  block(width: 100%)[
    #strong[Remark]#if title != none [ (#title)]#strong[.] #body
  ]
  v(0.45em, weak: true)
}
#let proof(body) = {
  v(0.2em, weak: true)
  block(width: 100%)[
    #emph[Proof.] #body #h(1fr) $square$
  ]
  v(0.55em, weak: true)
}
#let proof-sketch(body) = {
  v(0.2em, weak: true)
  block(width: 100%)[
    #emph[Proof sketch.] #body #h(1fr) $square$
  ]
  v(0.55em, weak: true)
}

#let one(cond) = $bold(1)_(#cond)$
#let Move = math.op("Move")

// Title block
#align(center)[
  #set text(hyphenate: false)
  #text(size: 14.5pt, weight: "bold")[
    Formalized Reset Threshold Bounds for Synchronizing Automata:\
    A Uniform $(9/70 + epsilon)n^3$ Bound and Weighted Preimage Methods
  ]
  #v(0.8em)
  #text(size: 10.5pt)[Takumi Kuroda]
  #v(0.25em)
  #text(size: 9pt, fill: luma(90))[Lean 4.36.0 / Mathlib Formalization Archive (`vive-math/projects/cerny`)]
]

#v(0.8em)

#pad(x: 1.4em)[
  #set text(size: 9.2pt)
  #align(center)[#strong[Abstract]]
  #v(0.3em)
  We present a self-contained Lean 4 formalization of reset threshold upper bounds for synchronizing deterministic finite automata (DFAs), organized around two complementary lines of investigation. First, for general synchronizing $n$-state DFAs over arbitrary alphabets, we establish a uniform cubic upper bound: for every $epsilon > 0$, there exists $N in bb(N)$ independent of the alphabet and transition function such that every synchronizing $n$-state DFA with $n >= N$ admits a reset word of length at most $(9/70 + epsilon)n^3$. Second, we develop a weighted preimage framework aimed at the quadratic Černý bound $(n-1)^2$ for structured families of automata. For strongly connected DFAs over finite alphabets with at least one non-surjective letter, we construct the pointwise-greatest minimal-deficit ("canonical") weight function via an $n$-step fixed-point iteration, classify unit-transfer letters and their truncations, and prove via a 5-state counterexample that nondecreasing preimage chains can require strictly greater than minimal deficit. Using this framework, we prove $(n-1)^2$ upper bounds for strongly connected automata with unit-residual, independently mobile weight layers of arbitrary height (under the relevant height/type conditions) and for two-layer automata with either cut-crossing short transfers or external cycles on weight-2 states (covering Kari's 6-state automaton). Finally, for the standard ring-and-chain family with $m >= 3$ and $k >= 1$, we classify the exact worst-case subset extension length as $n + 2$ with equality precisely on ring prefixes. All main theorems are machine-checked in Lean 4 (`v4.36.0`) using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`. Novelty relative to the existing literature is not claimed and has not been established.
]

#v(0.8em)

= Introduction and Preliminaries

Let $M = (Q, Sigma, delta)$ be a deterministic finite automaton (DFA) with finite state set $Q$ of cardinality $n = |Q|$ and alphabet $Sigma$, where each letter $a in Sigma$ acts on $Q$ as a transition map $f_a : Q -> Q$, written $q dot a = f_a(q)$. Words $w in Sigma^*$ act from left to right: $q dot (u a) = (q dot u) dot a$. For $S subset.eq Q$ we write $S w = {q dot w : q in S}$ and $w^(-1) S = {q in Q : q dot w in S}$, so preimages compose from right to left: $(u v)^(-1) S = u^(-1)(v^(-1) S)$.

A word $w in Sigma^*$ is a _reset word_ (or _synchronizing word_) if $|Q w| = 1$, i.e., there exists $p in Q$ such that $q dot w = p$ for all $q in Q$ (equivalently, $w^(-1){p} = Q$). An automaton admitting a reset word is called _synchronizing_, and the minimum length of a reset word is its _reset threshold_ $"rt"(M)$. The _Černý conjecture_ #link(<ref-cerny1964>)[[2]] asserts that every synchronizing $n$-state DFA satisfies $"rt"(M) <= (n-1)^2$. For $n = 1$, the empty word resets $M$ with $"rt"(M) = 0$; for $n = 2$, any synchronizing DFA has a non-injective (hence constant) letter, so $"rt"(M) <= 1$. While the general conjecture remains open, both cubic upper bounds and quadratic bounds for structured families have been extensively studied; see Volkov #link(<ref-volkov>)[[8]] for a survey.

*Alphabet finiteness convention.* Throughout this paper, $Q$ is always finite. The alphabet $Sigma$ may be arbitrary unless explicitly restricted: Theorems 2.1--2.2, Theorem 4.1, Theorem 5.2, and the reset-word and reachability parts of Theorem 5.3 allow arbitrary alphabets; constructions invoking the canonical weight (Theorem 3.2, Theorem 4.2, and the canonical-weight part of Theorem 5.3) require $Sigma$ to be finite (`[Fintype α]` in Lean); and Theorem 6.1 concerns the specific two-letter alphabet ${A, B}$ (`Bool` in Lean).

This paper documents a Lean 4 formalization (`projects/cerny/lean/`) of five groups of results, summarized in @tab-results. Every numbered theorem, proposition, and lemma stated here is formally verified in Lean 4.36.0 with Mathlib 4.36.0, relying only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and containing no `sorry` (illustrative remarks and external literature identifications are noted explicitly). Literature priority for the structured families and auxiliary formulations has not been checked.

#figure(
  {
    set text(size: 8.4pt)
    table(
      columns: (auto, 1.5fr, auto, 1.25fr),
      stroke: (x: none, y: 0.5pt + luma(160)),
      inset: 4pt,
      align: (left, left, left, left),
      table.header([*Result*], [*Statement*], [*Module*], [*Declaration*]),
      [Thm. 2.1--2.2], [Uniform $(9/70 + epsilon)n^3$ bound for all synchronizing DFAs], [`Cerny.Cubic`], [`CernyCubic.uniform`, `explicit_bound`],
      [Thm. 3.2], [Greatest minimal-deficit weight via $n$-step iteration], [`Cerny.Canonical`], [`CernyMass.canonical_good`, `canonical_greatest`],
      [Prop. 3.4], [5-state counterexample: minimal deficit for nondecreasing sync is 3], [`Cerny.MassExamples`], [`CernyMassExamples.cost_lower`, `one_extra`],
      [Thm. 4.1--4.2], [$(n-1)^2$ bound for arbitrary-height mobile weight layers], [`Cerny.Layers`], [`CernyLayers.short_reset`, `canonical_high_reset`],
      [Thm. 5.2], [$(n-1)^2 - (m-2)$ bound for cut-crossing two-layer DFAs], [`Cerny.TwoLayers`], [`CernyMass.TwoLayers.System.short_reset`],
      [Thm. 5.3], [$(n-1)^2$ bound with nondecreasing canonical weight (incl. Kari's DFA)], [`Cerny.TwoLayerCycle`], [`CernyBridge.TwoLayerCycle.Family.canonical_reset`],
      [Thm. 6.1], [Exact extension-length bound $e(S) <= n+2$ and equality classification], [`Cerny.Extension`], [`CernyBridge.Standard.extension_classification`],
    )
  },
  caption: [Overview of formalized theorems and their Lean 4 declarations under `projects/cerny/lean/Cerny/`.],
) <tab-results>

= A Uniform $(9/70 + epsilon)n^3$ Cubic Upper Bound

Our first main theorem establishes an asymptotic cubic upper bound with leading constant $9/70$ uniformly over all alphabets and transition functions. Following the classical $(1/6)n^3$ bound of Frankl #link(<ref-frankl>)[[4]] and Pin #link(<ref-pin>)[[7]] and later improvements (see Volkov #link(<ref-volkov>)[[8]]), our proof builds on Hong's merge-graph degree-comparison and block-transport framework #link(<ref-hong>)[[5]] together with Borisov's refinement breaking the $7/48 thin n^3$ barrier via whole-block neighborhood counting and potential optimization #link(<ref-borisov>)[[1]]. Every intermediate combinatorial and analytic inequality is proved directly inside the Lean development; we do not claim novelty for the constant $9/70$ relative to #link(<ref-borisov>)[[1]].

#theorem(title: "Uniform Cubic Bound")[
  For every real $epsilon > 0$, there exists $N in bb(N)$ such that for every alphabet $Sigma$, every finite state set $Q$ with $n = |Q| >= N$, and every synchronizing DFA $M = (Q, Sigma, delta)$, there exists a reset word $w in Sigma^*$ of length
  $ |w| <= (9/70 + epsilon) n^3. $
]

The uniform statement is derived from an explicit finite version parameterized by an integer precision $J >= 100$.

#theorem(title: "Explicit Finite Bound")[
  For every integer $J >= 100$, set
  $ K = J^8, quad P = 32 K^3 (2 K^3 + 4 K^2 + K^8) + 8 K^3 + K, quad "threshold"(J) = max(J^3, J P (4 K + 5)^(P + 1)). $
  For every synchronizing $n$-state DFA $M$ with $n >= max(J, J dot "threshold"(J))$, there exists a reset word $w$ satisfying
  $ |w| <= (9/70 + 21/J) n^3. $
]

Setting $J = max(100, ceil(21/epsilon))$ immediately yields Theorem 2.1. Because $"threshold"(J)$ grows super-exponentially in $J$, this bound is purely asymptotic and not intended for small $n$.

== Proof Architecture

The Lean proof (`Cerny/Cubic.lean` and its 24 supporting modules) proceeds in four stages.

*Stage 1: Merge graphs and stabilization.*
A word $w$ _compresses_ a subset $S subset.eq Q$ if $|S w| < |S|$, equivalently if two distinct states $x, y in S$ merge under $w$ ($x dot w = y dot w$). For each $t in bb(N)$, define the _merge graph_ $G_t$ on $Q$ by joining distinct $x, y in Q$ whenever some word of length at most $t$ merges them (`CernyThreshold.Merges`, `CernyTransport.graph`). A subset $S$ that cannot be compressed in $t$ steps is an independent set in $G_t$ (`CernyRanks.drop_of_merge`).

Assuming first that $M$ is strongly connected, fix $K = J^8$. Along a geometric sequence of length bounds, we select an interval where the minimum achievable image size decreases negligibly (`CernyIntervals.stable`). Let $v$ achieve the minimum image size at the left endpoint, set $X = Q v$ with $m = |X|$, and form an induced automaton on $X$ whose letters are maps $x mapsto x dot (u v)$ for words $u$ of length $< n$. This induced automaton is synchronizing and completely transitive in a single step (`CernyReturn.one_step`, `CernyReturn.sync`).

*Stage 2: Block transport and uncrossing.*
Let $L$ be the outer compression horizon before the first compression of the current active subset $S subset.eq X$, so $S$ is an independent set in $G_L$. Inside $[0, L]$, we pick a calm sub-interval $[s, u]$ ($s < t <= u <= L$) on which the degrees of $G_t |_X$ barely grow: there exists a common lower bound $d$ such that $d <= deg_(G_s)(x)$ and $deg_(G_u)(x) <= d + 2 floor(n/P)$ for all $x in X$ (`CernyIntervals.calm`). Partition $Q$ into _blocks_ $v^(-1)(x)$ for $x in X$. Counting edges of $G_t$ both by whole blocks contained in neighborhoods and by vertex degrees (`CernyBlockCount`, `CernyBlockTransport.time_le`) yields, up to $O(1/J)$ error terms with $c = (n-m)/n$ and $p = d/n$,
$ t / n^2 <= min{ c^2 + (1+c)/2 dot p, (c+p)/2 }. $

Second, let $a = |S|$ for the $G_L$-independent set $S subset.eq X$. For ordered pairs of subsets $(A, B)$ of $X$, let $"links"(A, B) = |{(x, y) in A times B : {x, y} in E(G_t)}|$ be the ordered incidence count of edges from $A$ to $B$. Uncrossing two ordered pairs $(A, B)$ and $(C, D)$ satisfies the exact inequality (`CernyExpansion.uncross` in `Cerny/Edges.lean`):
$ "links"(A inter C, B union D) + "links"(A union C, B inter D) <= "links"(A, B) + "links"(C, D). $
Applying this uncrossing inequality to pairs of short-word images and a penalized score function (`CernyExpansion.score_uncross` in `Cerny/Atoms.lean`, `CernyExpansion.expansion`, `CernyDegree.disparity`) yields the finite inequality: whenever $n <= a K$,
$ d K < 10 m quad "or" quad (2 a + d) K <= m K + 20 m. $

*Stage 3: Low-degree phase.*
Let $(1-b)n$ be the minimum image size achievable by a word of length at most $2 n^2$. Consider the first time the maximum degree of $G_t |_X$ exceeds a chosen threshold, and take a newly appearing edge with shortest merging word $w$. Applying prefixes of $w$ to its endpoints produces a sequence of distinct edges. Letting $Y_i$ be the image of $X$ after prefix $i$, any later edge ($j > i$) whose endpoints lie in $Y_i$ pulls back to a strictly shorter merge in $X$ (`CernyThreshold.ShortestPath.pullback`, `CernyThreshold.first_degree`). Sampling vertices and applying a Frankl--Pin-type packing estimate #link(<ref-frankl>)[[4]], #link(<ref-pin>)[[7]] (`CernyPacking`, `CernySamplingScale.sample_bound`, `CernyEnvelope.before`) bounds the duration of this low-degree phase by $b^2 n^2 / 2$ up to $O(1/J)$ error.

*Stage 4: Potential summation and reduction.*
Set $x = 1 - a/n$, which increases by at least $1/n$ at each compression step. Across the transition point $h = (1+c)/2$ (shifted by $1/J$ in the finite proof), the normalized per-step compression cost $t/n^2$ is bounded in main terms by
$ Phi(x) = cases(
  min{ c^2, c/2, b^2/2 } & "if" x < h,
  min{ x - 1/2, c^2 + (1+c)(x - h) } & "if" x >= h.
) $
Choosing an explicit piecewise antiderivative $F$ (`CernyPotential.total_le`, `CernyEnvelope.estimate`, `CernyCompression.compress`), we bound the Riemann-sum accumulation by $F(1) - F(b) <= 9/70 + 1/J$. Including the initial image-reduction word and the final small-subset steps gives $(9/70 + 20/J)n^3$ for strongly connected automata (`CernyGreedy.greedy`, `CernyCubic.strong`). Finally, for an arbitrary synchronizing DFA, we map all states into the unique sink strongly connected component $C$ (`CernyReduction.reduce`): if $|C| >= "threshold"(J)$, we apply the strong bound on $C$ and add at most $(1/J)n^3$ for reaching $C$; if $|C| < "threshold"(J)$, then $J |C| <= n$ and an elementary cubic bound on $C$ already stays well within $(9/70 + 21/J)n^3$.

= Canonical Weights, Unit Transfers, and Limitations

We now turn to the weighted extension method for proving $(n-1)^2$ upper bounds. Fix a DFA $M = (Q, Sigma, delta)$ with finite $Q$, and let $p : Q -> bb(N)_(>0)$ be a positive integer weight function. For $S subset.eq Q$, define its weight $mu_p(S) = sum_(x in S) p(x)$. For a letter $f : Q -> Q$ and $y in Q$, define the fiber $F_f(y) = {x in Q : f(x) = y}$ and the _incoming mass_
$ I_f(p, y) = sum_(x in F_f(y)) p(x). $
Since every state belongs to a unique fiber, $mu_p(f^(-1) S) = sum_(y in S) I_f(p, y)$ and $sum_(y in Q) I_f(p, y) = sum_(y in Q) p(y)$ (`CernyMass.total`). Define the _deficit_ of $f$ with respect to $p$ by
$ D_f(p) = sum_(y in Q) max(0, p(y) - I_f(p, y)). $
By conservation of total mass, $D_f(p)$ equals the total surplus $sum_(y in Q) max(0, I_f(p, y) - p(y))$ (`CernyMass.deficit_eq_surplus`). Let $h_f = |Q without f(Q)|$ be the number of _holes_ (excluded states) of $f$. Every hole has $I_f(p, y) = 0$ and $p(y) >= 1$, so $D_f(p) >= h_f$ (`CernyMass.missed_le_deficit`), with equality for $p equiv 1$.

#proposition(title: "Minimal Deficit Characterization")[
  For a positive weight function $p : Q -> bb(N)_(>0)$, the following are equivalent (`CernyMass.good_iff_minimal`):
  + $D_f(p) = h_f$ for every letter $f$.
  + $p(y) <= max(1, I_f(p, y))$ for every letter $f$ and every state $y in Q$.
]

#proof[
  Equality $D_f(p) = h_f$ holds if and only if every hole $y in Q without f(Q)$ has $p(y) = 1$ and every state $y in f(Q)$ has $p(y) <= I_f(p, y)$. Since $I_f(p, y) >= 1$ for $y in f(Q)$ and $I_f(p, y) = 0$ for $y in.not f(Q)$, these two conditions combine into $p(y) <= max(1, I_f(p, y))$.
]

We call a positive weight function satisfying condition (2) _good_ (`CernyMass.Good M p`). When $Sigma$ is finite, let $H = sum_(f in Sigma) h_f$ be the total number of holes counted with multiplicity across letters.

#theorem(title: "Height Bound and Canonical Greatest Weight")[
  Assume $Sigma$ is finite, $M$ is strongly connected, and $H > 0$.
  + Every good weight $p$ satisfies $1 <= p(x) <= 1 + H$ for all $x in Q$ (`CernyMass.Good.height`).
  + Define the simultaneous relaxation operator
    $ R(q)(y) = min( {q(y)} union { max(1, I_f(q, y)) : f in Sigma } ) $
    and iterate $p_(i+1) = R(p_i)$ starting from $p_0 equiv 1 + H$. Then $p_n = R^n(p_0)$ is a fixed point of $R$ (`rounds_stable`), is good (`canonical_good`), and is pointwise greatest among all good weights: $p(x) <= p_n(x)$ for every good $p$ and every $x in Q$ (`canonical_greatest`).
]

#proof[
  For (1), associate to each pair $(f, y)$ the integer interval $[p(y), I_f(p, y)) inter bb(Z)$, whose cardinality is $max(0, I_f(p, y) - p(y))$. The union of all such intervals has cardinality at most $sum_f D_f(p) = H$. Given any path from $x$ to a hole $b$ (where $p(b) = 1$) and any integer $i$ with $p(b) <= i < p(x)$, let $u ->^f y$ be the first edge along the path with $p(y) <= i$. Then $p(y) <= i < p(u) <= I_f(p, y)$, so $i$ lies in the interval of $(f, y)$. Hence $p(x) - 1 <= H$ (`height_drop`).

  For (2), start from any $q_0 : Q -> bb(N)$ and set $q_(i+1) = R(q_i)$. Values are nonincreasing: $q_(i+1) <= q_i$. We prove by induction on $i >= 1$ that if $q_i(y) < q_(i-1)(y)$, then at least $i$ states $z in Q$ satisfy $q_i(z) <= q_i(y)$ (`drop_count`). The base case $i = 1$ holds by taking $z = y$. For $i + 1$, suppose $q_(i+1)(y) < q_i(y)$ and let $f$ be a letter attaining $q_(i+1)(y) = max(1, I_f(q_i, y))$. Since $q_i(y) <= max(1, I_f(q_(i-1), y))$, we must have $I_f(q_i, y) < I_f(q_(i-1), y)$, so some $x in F_f(y)$ dropped at round $i$: $q_i(x) < q_(i-1)(x)$ (`previous_drop`). By induction, at least $i$ states have $q_i(z) <= q_i(x) <= I_f(q_i, y) <= q_(i+1)(y) < q_i(y)$. These $i$ states are distinct from $y$ and still satisfy $q_(i+1)(z) <= q_i(z) <= q_(i+1)(y)$; adding $y$ gives at least $i + 1$ states. Since $|Q| = n$, no state can drop at round $n + 1$, so $q_n$ is a fixed point.

  Finally, $R$ is monotone and preserves $p <= q$ whenever $p$ is good (`Good.le_rounds`). Since $1 <= p_0$, we get $1 <= p_n$, so the fixed-point condition makes $p_n$ good. By (1), every good $p$ satisfies $p <= p_0$, hence $p <= p_n$.
]

== Unit Transfers and Truncation

A letter $f$ realizes a _unit transfer_ from $r$ to $s$, written $Move(p, f, s, r)$ (`CernyMass.Move`), if for all $y in Q$,
$ I_f(p, y) + one(y = r) = p(y) + one(y = s). $
Summing over $y in S$ immediately gives the preimage weight identity (`CernyMass.Move.preimage`):
$ mu_p(f^(-1) S) - mu_p(S) = one(s in S) - one(r in S). $ <eq-unit-transfer>

For $k >= 1$, define the _truncated weight_ $p^((k))(x) = min(k, p(x))$. Because $min(k, I_f(p, y)) <= I_f(p^((k)), y)$ pointwise (`CernyMass.incoming_cap_le`), truncation does not increase pointwise deficit (`deficit_cap_pointwise`) and preserves `Good` (`Good.cap`). Moreover, unit transfers have a rigid structure and behave cleanly under truncation.

#proposition(title: "Classification and Truncation of Unit Transfers")[
  Suppose $Move(p, f, s, r)$ holds with $s != r$ and $p > 0$.
  + *Permutation case* (`Move.perm`): If $f$ is bijective, then $p(r) = p(s) + 1$.
  + *Merge case* (`Move.card_fibers`, `Move.merge`): If $f$ is not bijective, then $r$ is the unique hole of $f$ with $p(r) = 1$, there is a unique _duplicate state_ $z$ with $|F_f(z)| = 2$ (all other states in $f(Q)$ have singleton fibers), and the weights of the two preimages of $z$ are ${1, p(s)}$ as a multiset.
  + *Truncation* (`Move.cap_high`, `Move.cap_perm`, `Move.cap_merge`): For $k >= 1$, the truncated weight $p^((k))$ satisfies:
    - $Move(p^((k)), f, s, r)$ if $p(s) < k$;
    - $Move(p^((k)), f, r, r)$ (zero residual) if $k <= p(s)$ and $f$ is bijective;
    - $Move(p^((k)), f, z, r)$ if $k <= p(s)$ and $f$ merges a pair into $z$.
]

== Necessity of Extra Deficit for Nondecreasing Preimages

A reset word $w = a_1 dots a_ell$ mapping $Q$ to $y$ induces a preimage chain ${y} = S_0, S_1, dots, S_ell = Q$ where $S_i = a_(ell - i + 1)^(-1) S_(i-1)$. We call this chain _nondecreasing_ for $p$ if $mu_p(S_i) >= mu_p(S_(i-1))$ for every step $i$. Although canonical weights yield step-by-step nondecreasing reset words in the finite-alphabet family of Theorem 5.3 (including Kari's 6-state automaton), minimal-deficit weights do not suffice for arbitrary synchronizing DFAs.

#proposition(title: "5-State Counterexample to Minimal-Deficit Nondecreasing Sync")[
  Consider the 5-state DFA $M$ on $Q = {0,1,2,3,4}$ with transitions
  $ A = (4, 3, 0, 3, 2), quad B = (1, 3, 0, 2, 3). $
  Then:
  + The reset threshold of $M$ is $10$ (`CernyMassExamples.shortest`), achieved by `BABAAABABA` mapping $Q$ to $3$.
  + The only good weights are $(1,1,1,1,1)$ and the canonical weight $p = (1,1,1,2,1)$ (`good_iff`, `canonical_eq`).
  + Under every good weight (equivalently, every positive weight with $D_A + D_B = 2$), no reset word has a nondecreasing preimage chain (`must_drop`, `cost_lower`).
  + For $p' = (1,1,2,2,1)$, we have $D_A(p') + D_B(p') = 2 + 1 = 3$, and the optimal word `BABAAABABA` has a nondecreasing preimage chain (`one_extra`).
]

#proof[
  Since $1$ is the unique hole of $A$ and $4$ is the unique hole of $B$, any good weight has $p(1) = p(4) = 1$, and $p(0) <= p(2) <= p(4) = 1$ (via $A$) together with $p(3) <= p(1) + p(4) = 2$ (via $B$). Thus $p in {(1,1,1,1,1), (1,1,1,2,1)}$. Under $p = (1,1,1,2,1)$, the family of 8 subsets reachable from singletons without decreasing $mu_p$ is closed:
  $ {0}, {1}, {2}, {3}, {4}, {1,3}, {1,4}, {0,1,4}. $
  Every transition leaving this family goes either to $emptyset$ or from ${0,1,4}$ (weight 3) to ${0,2}$ (weight 2), both strictly decreasing weight under both good weights. Hence $Q$ is unreachable nondecreasingly when $D_A + D_B = 2$. Increasing $p(2)$ to $2$ raises the weight of ${0,2}$ to $3$, making the preimage chain of `BABAAABABA` from ${3}$ nondecreasing with weights $(2,3,3,3,4,4,4,5,5,6,7)$.
]

= Quadratic Bounds for Multi-Layer Automata

We now show that when the weight layers are independently mobile and every letter has unit residual, a top-down filling strategy achieves the Černý bound $(n-1)^2$ for arbitrarily many layers (`Cerny/Layers.lean`).

Given a positive weight function $p : Q -> bb(N)_(>0)$, define the $i$-th _layer_ $L_i = {x in Q : p(x) = i}$. We say that the layers are _independently mobile_ (`Independent M p`) if for every $i$ and every $x, y in L_i$, there exists a word $w$ consisting of bijective letters that preserve $p$ and fix every state outside $L_i$ pointwise, such that $x dot w = y$. We say $M$ has _unit residual_ (`UnitResidual M p`) if for every letter $a$ there exist $s, r in Q$ (possibly $s = r$) with $Move(p, f_a, s, r)$.

Under unit residual, every letter falls into one of four types:
- Zero residual ($s = r$): a bijection preserving every layer $L_j$.
- Type $P_i$: a bijection with $p(s) = i$, $p(r) = i+1$, moving one state from $L_(i+1)$ to $L_i$ (at $s$) and one from $L_i$ to $L_(i+1)$ (at $r$).
- Type $B_i$: a non-bijection whose unique duplicate state $t$ equals $s$, with $p(s) = i$, hole $r in L_1$, and duplicate preimage weights ${1, i}$.
- Type $D_i$: a non-bijection with duplicate state $t != s$, $p(s) = i$, $p(t) = i+1$, hole $r in L_1$, duplicate preimage weights ${1, i}$, and a single preimage of $s$ in $L_(i+1)$.

Writing $c_j(S) = |S inter L_j|$ and $[x] = one(x in S)$, all three non-trivial types obey a unified layer-count law (`CernyLayers.Law`):
$ c_j(f^(-1) S) - c_j(S) = ([t] - [r]) one(j = 1) + ([s] - [t]) (one(j = i+1) - one(j = i)), $
with $t = r$ for $P_i$ and $t = s$ for $B_i$.

Let $h$ be the maximum weight of any duplicate state across all non-bijective letters (`NoHigher M p h`), and set $H_max = max_(x in Q) p(x)$.

#theorem(title: "Arbitrary-Height Unit-Residual Bound")[
  Let $M$ be a strongly connected $n$-state DFA ($n >= 2$) with positive weight $p$ having unit residual and independently mobile layers, and suppose at least one letter is non-bijective, with maximum duplicate-state weight $h$. Assume one of the following holds (`CernyLayers.short_reset`, `high_reset`):
  + $h >= 3$, and if $h = 3$ then either $|L_1| >= 2$ or $M$ is synchronizing;
  + $h = 2$ and there is a letter of type $B_2$;
  + $h = 2$ and there is a letter of type $P_1$.
  Then $M$ admits a reset word of length at most $(n-1)^2$.
]

#proof-sketch[
  Truncate $p$ to $min(h, p)$, merging all layers $i >= h$ into a single top block $C = union.big_(i >= h) L_i$ of size $K = |C|$. Strong connectivity yields a downward crossing at every boundary $1 <= i < H_max$ (`drop_link`), so all layers $L_1, dots, L_(H_max)$ are nonempty (`Tower.nonempty`), every boundary $1 <= i < h$ has a link of type $P_i$ or $D_i$, and since no $D_i$ exists for $i >= h$, every boundary $h <= i < H_max$ has a $P_i$, making the action on $C$ transitive while preserving lower-layer cardinalities (`CernyLayers.cap_tower`). Set $n_i = |L_i|$ for $i < h$ (and identify $L_h$ with $C$ after truncation).

  In any transitively mobile set of size $l$ containing $v$ active states, moving a target state into $S$ costs at most $l - v$ steps ($v > 0$) and moving it out costs at most $v$ steps ($v < l$). For any $1 <= i < h$, let $u = |S inter L_i|$ and $v = |S inter L_(i+1)|$ with $u > 0$ and $v < |L_(i+1)|$. Given a link ($P_i$ or $D_i$), a single-layer lift transfers one state from $L_i$ to $L_(i+1)$ (`Link.slide`) under the following safety condition:
  - if the link is $P_i$, or if it is $D_i$ with $i = 1$ and $u = 1$, or if it is $D_i$ with $i > 1$ and $L_1 inter S = emptyset$, the lift costs at most $n_i - u + v + 1$ steps;
  - if the link is $D_i$ with $i > 1$ and $0 < |S inter L_1| < n_1$, moving the hole $r in L_1$ out of $S$ adds at most $|S inter L_1|$ extra steps, giving total cost at most $n_i - u + v + |S inter L_1| + 1$.
  Iterating `Link.slide` upward through empty lower layers yields the cumulative lift bound `Tower.lift`.

  *Case 1: A direct merge $B_h$ exists ($h >= 2$).*
  Start from ${s}$ (the duplicate state of $B_h$ in $C$). To increase $|S inter C|$ from $u$ to $u + 1$, position $s in S$, apply $B_h^(-1)$ (adding one state to $L_1$), and lift it through $L_1, dots, L_(h-1)$ to $C$; this costs at most
  $ (K - u) + 1 + sum_(i < h) n_i + u = n + 1, $
  with $K - 1$ steps saved on the first iteration since $s in S$ initially. Hence filling $C$ takes at most $n(K - 1)$ steps. Once $C subset.eq S$, filling $L_(h-1), dots, L_1$ in descending order costs at most $1 + 2 + dots + A = A(A+1)/2$ where $A = n - K$ (`fill_below`, `Direct.short_reset`). The total is
  $ n(K - 1) + (A(A+1))/2 = (n-1)^2 - ((A-1)(2n - A - 2))/2 <= (n-1)^2. $

  *Case 2: $h >= 3$ and no $B_h$ exists, so a delayed merge $D_(h-1)$ exists.*
  Let $P = L_(h-1)$, $T = |P|$, and $R = sum_(i < h-1) n_i$, so $n = R + T + K$ with $R >= 1$. Let $D = D_(h-1)$ have duplicate state $t in C$ and transfer target $s in P$. Starting from ${t}$, one step of $D^(-1)$ places one state in $L_1$ and one in $P$. Whenever $L_1 inter S = emptyset$, $s in S$, and $t in S$, applying $D^(-1)$ adds one state to $L_1$ alone.
  - If $T >= 2$: lifting the initial $L_1$ state to $P$ and one of the two $P$-states to $C$ reaches $|S inter P| = |S inter C| = 1$ in $R + T + 1$ steps. Each subsequent increment of $|S inter C|$ from $u$ to $u + 1$ (maintaining $|S inter P| = 1$) costs at most
    $ (K - u) + (T - 1) + 1 + (R + 1) + (T - 2) + u + 1 = n + T. $
    Filling the remaining $T - 1$ states of $P$ costs $R + T + 1$ each, and filling the lower $R$ states costs at most $R(R+1)/2$. The total is
    $ F = T(R + T + 1) + (K - 1)(n + T) + (R(R+1))/2 = (n-1)^2 - ((R-1)(2n - R - 2))/2 <= (n-1)^2. $
  - If $T = 1$: instead of holding two states in $P$, we park the newly created $L_1$ state in $L_(h-2)$, lift the $P$-state to $C$, and then lift the parked state into $P$. When $h >= 4$, $L_1$ is empty during the lift from $P$ to $C$, so no extra avoidance step is needed ($eta = 0$). When $h = 3$ and no $P_2$ exists, lifting from $P$ to $C$ via $D_2$ requires moving its hole $r in L_1$ out of $S$, which adds at most $eta = 1$ step per $C$-increment when $R >= 2$. The slack $(R-1)(2n - R - 2)/2 = (R-1)(K + R/2) >= K + 1$ absorbs $K eta$. When $h = 3$, $R = T = 1$, and neither $B_3$ nor $P_2$ exists, any pair consisting of one state in $C$ and one distinct state can never merge under any letter (`pair_invariant`, `passage_of_sync`), contradicting synchronizability.

  *Case 3: $h = 2$ with $D_1$ and $P_1$.*
  Here $|D_1^(-1) S| - |S| = one(t in S) - one(r in S)$. Starting from $D_1^(-1) {t}$ (size 2), each of the remaining $n - 2$ cardinality increments costs at most $n$ steps (using $P_1^(-1)$ to break out of $|S inter L_1| = |L_1|$ or $|S inter C| = 0$), giving at most $1 + n(n-2) = (n-1)^2$ steps.
]

Applying Theorem 4.1 to the canonical weight over a finite alphabet eliminates the synchronizability hypothesis automatically.

#theorem(title: "Canonical-Weight Multi-Layer Bound")[
  Let $M$ be a strongly connected DFA over a finite alphabet $Sigma$ such that every letter has at most one hole, at least one letter has a hole, the canonical weight $p = "canonical"(M)$ has independently mobile layers, and $H_max = max_(x in Q) p(x) >= 3$. Then $M$ is synchronizing with reset threshold at most $(n-1)^2$ (`CernyLayers.canonical_high_reset`, `good_high_reset`).
]

#proof[
  By Proposition 3.1, every letter with zero holes has residual $0$ and every letter with one hole has deficit $1$, hence unit residual (`unit_of_good`). No bijection can cross layers (`no_pure_of_good`). By strong connectivity, a path from $L_(H_max)$ ($H_max >= 3$) to a hole must cross downward out of $L_(H_max)$; since it cannot be a bijection, that edge belongs to a letter of type $D_(H_max - 1)$, giving $h = H_max >= 3$. Likewise, any path from a state of weight at least $3$ to a hole must take a downward step from weight $> 1$ into $L_1$, which must belong to a letter of type $D_1$. Because $D_1$ requires two distinct states $s, r in L_1$, we have $|L_1| >= 2$. Thus Theorem 4.1(1) applies without assuming synchronizability.
]

#remark(title: "5-State Example")[
  For $Q = {0,1,2,3,4}$ with $a = (1,0,2,3,4)$, $b = (0,1,3,2,4)$, $c = (2,2,0,3,4)$, $d = (4,1,4,3,2)$, the canonical iteration gives $(3,3,3,3,3) -> (1,1,3,3,3) -> (1,1,2,3,3) -> (1,1,2,2,3)$. Layers $L_1 = {0,1}$ and $L_2 = {2,3}$ are independently swapped by $a$ and $b$, while $L_3 = {4}$. Theorem 4.2 guarantees a reset word of length $<= 16$; the construction yields `dadcbdbdcbd` of length $11$ mapping $Q$ to $4$ (this illustrative example is checked directly rather than formalized as a separate Lean declaration).
]

= Two-Layer Automata with Cut-Crossing or External Cycles

When $h = 2$, Theorem 4.1 leaves open the case where neither $B_2$ nor $P_1$ is present. We handle two natural classes of two-layer automata with weight $1$ on $R$ ($|R| = m >= 3$) and weight $2$ on $H$ ($|H| = k >= 1$), where $Q = R union.sq H$ and $n = m + k$ (`Cerny/TwoLayers.lean`, `Cerny/TwoLayerCycle.lean`).

First, we record a structural criterion guaranteeing that the weight takes only values $1$ and $2$: if $M$ is strongly connected with a hole, $p$ is good, every letter has at most one hole, and surplus occurs only on weight-1 states, then $p(x) <= 2$ for all $x in Q$ (`CernyMass.TwoLayers.height_le_two`).

Lemma 5.1 and Theorem 5.2 assume three hypotheses on $(M, R, H)$ (which also hold automatically for the family of Theorem 5.3 whenever reachability holds):
1. Every letter either maps $R$ into $R$, or merges a unique 2-element subset $D subset.eq R$ into a single state in $H$ (called a _head_) while mapping $R without D$ into $R$.
2. Every letter $a$ and every $y in H$ satisfy $I_a(p, y) = 2$.
3. Every state in $H$ is reachable from $R$.

#lemma(title: "First-Hit Preimage Lemma")[
  Under hypotheses (1)--(3), for every nonempty $T subset.eq H$, a shortest word $v$ mapping some state of $R$ into $T$ has length at most $k - |T| + 1$ (`first_exists`). Moreover, $mu_p(v^(-1) T) = mu_p(T)$ with $|v^(-1) T inter R| = 2$ (`First.low`), and $mu_p(v^(-1)(Q without T)) = mu_p(Q without T)$ with $|v^(-1)(Q without T) inter R| = m - 2$ (`First.high`).
]

#proof[
  A shortest path from $R$ to $T$ visits only distinct intermediate states in $H without T$, so $|v| <= k - |T| + 1$. Every proper suffix of $v$ keeps the preimage of $T$ inside $H$, where hypothesis (2) preserves weight at each step. The first letter of $v$ enters $H$ from $R$ exclusively through its merging pair $D$ of total weight $2$, preserving weight and placing exactly $D$ in $R$. The second claim follows by taking complements.
]

== Cut-Crossing Short Transfers

#theorem(title: "Cut-Crossing Two-Layer Bound")[
  Assume hypotheses (1)--(3) with $m >= 3, k >= 1$. Suppose that for every nonempty proper subset $P subset.neq R$, there exist a word $w$ of length at most $m - 1$, $s in P$, and $r in R without P$ such that $Move(p, f_w, s, r)$ holds (`CernyMass.TwoLayers.Crosses`). Then $M$ admits a reset word of length at most $(n-1)^2 - (m-2)$ (`System.short_reset`).
]

#proof[
  Starting from a head $z in H$, one preimage step places $P = D$ ($|P| = 2$) with weight $2$. Whenever $0 < |P| < m$, the cut-crossing hypothesis provides a word $w$ of length $<= m - 1$ that increases $mu_p(S)$ by $1$ via @eq-unit-transfer. Whenever a boundary ($P = emptyset$ with $2 <= t <= k$, or $P = R$ with $0 <= t <= k - 1$, where $t = |S inter H|$) is hit, Lemma 5.1 restores $0 < |P| < m$ without changing weight in at most $k - t + 1$ or $t + 1$ steps, respectively. Because each boundary value of $t$ occurs at most once (weight strictly increases between visits), the total length for the $m + 2k - 2$ increments and all boundary exits is at most
  $ 1 + (m - 1)(m + 2k - 2) + sum_(t=2)^k (k - t + 1) + sum_(t=0)^(k-1) (t + 1) = (n - 1)^2 - (m - 2). $
]

== Ring-and-Chain Automata with External Cycles

Now take $R = bb(Z)/m bb(Z)$ ($m >= 3$) and $H$ of size $k >= 1$. Consider an automaton having:
- A cyclic letter $A$ acting as $x mapsto x + 1$ on $R$ and as an arbitrary permutation on $H$.
- A nonempty family of branching letters ${B_i}_(i in I)$: each $B$ selects distinct $s_B, r_B in R$, a 2-element set $D_B subset.eq R$, and a chain of $L_B$ distinct states $c_1, dots, c_(L_B) in H$ ($1 <= L_B <= k$), acting as
  $ D_B -> c_1 -> dots -> c_(L_B) -> s_B, $
  mapping $R without D_B$ bijectively onto $R without {s_B, r_B}$, and acting as an arbitrary permutation on $H without {c_1, dots, c_(L_B)}$.
- Optionally, additional letters mapping $R$ into $R$ and permuting $H$.

Let $G <= bb(Z)/m bb(Z)$ be the additive subgroup generated by all differences $r_B - s_B$. We assume that every $D_B$ intersects every coset of $G$ (`Covered`). (Equivalently, either $G = R$, or $[R : G] = 2$ and each $D_B$ contains one even and one odd residue.)

#theorem(title: "Two-Layer Ring-and-Chain Bound")[
  In the family above (over an arbitrary alphabet $Sigma$), $M$ is synchronizing if and only if every state of $H$ is reachable from $R$ (`sync_iff_reachable`). When this holds, $M$ admits a reset word $w$ of length at most $(n-1)^2$ whose preimage chain increases $mu_p$ by $0$ or $1$ at every individual letter (`Family.short_reset`, `Family.rising_reset`). Moreover, when $Sigma$ is finite, the canonical weight equals $p$ (`Family.canonical`), so the same reset word has step-by-step nondecreasing canonical weight (`Family.canonical_reset`).
]

In Lean, `Kari.short_reset` certifies a reset word of length at most $(6-1)^2 = 25$ for the 6-state DFA with $m = k = 3$, $A = (1,2,0,4,5,3)$, $B = (3,1,3,0,4,5)$, $L = 1$, $D_B = {0,2}$, $s_B = 0$, $r_B = 2$; up to state relabeling this is Kari's 6-state automaton #link(<ref-kari>)[[6]], whose known exact reset threshold is $25$ #link(<ref-volkov>)[[8]] (neither the relabeling isomorphism nor the lower bound $25$ is formalized here). Theorem 5.3 also extends the full-chain case $L_B = k$ (`CernyBridge.short_reset_of_covered`, and `CernyBridge.Circle.short_reset_of_covered` for the degenerate $k = 0$ case).

#proof-sketch[
  After any branching preimage or boundary exit, the two states of some $D_C$ agree in membership in $P = S inter R$ (we call $S$ _aligned_). By the coset-covering hypothesis (`CernyBridge.cross_covered`), whenever $0 < |P| < m$ there exist $B$ and $0 <= j < m$ with $s_B + j in P$ and $r_B + j in.not P$, so $(B A^j)^(-1)$ increases $mu_p$ by $1$ in $j + 1 <= m$ steps while preserving weight at each of the $j$ rotations.

  Allocating $m$ steps to each of the $m + 2k - 2$ increments leaves a budget of $(m+k-1)^2 - m(m+2k-2) = (k-1)^2$, whereas the raw sum of the initial step and boundary exits ($2 <= t <= k$ for $P = emptyset$ and $1 <= t <= k - 1$ for $P = R$, since the tail $c_(L_B)$ lies in $T$ after every increment) is $1 + sum_(t=2)^k (k-t+1) + sum_(t=1)^(k-1) (t+1) = k^2$. Thus $2k - 1$ saved steps suffice.

  For any subset $P subset.eq R$, let $c(P)$ be the minimum $j + 1$ over all branching letters $B'$ and $0 <= j < m$ achieving a valid crossing from $P$. For each branching letter $B$, define the per-branch savings $alpha_B = m - c(D_B)$ and $beta_B = m - c(R without D_B)$, together with the aggregate maxima $alpha = max_B alpha_B$ and $beta = max_B beta_B$ (in Lean, `Fast` and `FastHigh` record $alpha >= 1$ and $beta >= 1$). Averaging over all $m$ rotations gives $alpha_B + beta_B >= 1$ for every $B$. Three regimes complete the accounting (`Family.solve_large` handles regimes 1 and 2 together):
  1. *Multiple distinct heads:* Let $ell_1 <= ell_2 <= dots <= ell_k$ be the sorted shortest-path distances from $R$ to states in $H$. With at least two distinct heads (distance $1$), we have $ell_i <= i - 1$ for $i >= 2$ (`First.via_heads`), saving $2k - 3$ steps across boundary exits; the remaining $2$ steps come from $alpha >= 1$ (initial step plus $t = k$) or $alpha = 0$ (where every $beta_B >= 1$, plus $1$ step saved in the first two increments).
  2. *Common head with $m >= 4$:* Because all branching letters share the same head, any shortest first-hit word can choose its initial branching letter freely (so a branch witnessing $alpha >= 1$ or $beta >= 1$ can always be selected upon boundary exit). Using a potential function $C(S)$ satisfying $|v| + C(S') <= m + "extra"(mu_p(S)) + C(S)$ at each combined exit-and-increment step (`Family.solve`, `CernyBridge.sum_budget`), if $alpha, beta >= 1$ we save at the initial step and immediately after every boundary exit. If $beta = 0$ (resp. $alpha = 0$), increments from $|P| = m - 1$ (resp. $|P| = 1$) save $1$ step without colliding with post-exit states (since $2 < m - 1$); when $alpha = 0$, one final step is recovered by a short case analysis on $k$ and the chain lengths $L_B$.
  3. *Common head with $m = 3$ (`Schedule.solve`):* Fix a single branching letter $B$ of chain length $L = L_B$ and set $b = k - L$, and restrict attention to subsets satisfying the fixed-branch invariant `Schedule.Good` (alignment specifically with $D_B$ and membership of $B$'s tail $c_L in T$, both preserved across increments by `gain_good`). Under this invariant, the parity of $mu_p(S) = |P| + 2|T|$ forces $P in {D_B, emptyset}$ at even weights and $P in {R without D_B, R}$ at odd weights. Thus, after performing the boundary exit whenever $P = emptyset$ or $P = R$ (`Good.prepare_even`, `Good.prepare_odd`), the interior ring part before each scheduled increment is uniquely determined: $D_B$ at even weights and $R without D_B$ at odd weights, with rotation counts $e, o in {0,1,2}$ satisfying $e + o <= 3$. Increment savings are $k(4 - e - o) + (2 - e) >= k$, and boundary-exit savings via the chain of length $L$ are at least $k - 1 + b(b-3)/2 >= k - 2$. Only the tight case $(e, o) = (2, 1)$ and $b in {1, 2}$ can lack $1$ step (`Schedule.critical_numbers`), and tracing weights $3, 4, 5, 6$ yields a contradiction for both $L >= 2$ (`Tight.long`) and $L = 1$ (`Tight.short`).

  For necessity in `sync_iff_reachable`, let $w$ be a reset word mapping $Q$ to $q_0$ and let $y in H$. If $y = q_0$, then $y$ is immediately reachable from any state of $R$ via $w$. Otherwise $w$ misses $y$; taking the longest suffix $v$ of $w$ whose image contains $y$, any state $z$ with $z dot v = y$ must be a hole of the letter immediately preceding $v$ (`suffix_from_hole`), and every hole of every letter lies in $R$.
]

= Exact Extension-Length Classification for the Standard Family

Specializing Section 5 to a single branching letter with $L = k$ (and including the degenerate $k = 0$ case) yields the _standard ring-and-chain family_ $M(m, k)$ ($m >= 3, k >= 0$, $n = m + k$) on $Q = R union.sq Z$, where $R = bb(Z)/m bb(Z)$ and $Z = {z_1, dots, z_k}$ (`Cerny/Standard.lean`):
- $A$ advances the ring ($x mapsto x + 1$) and fixes every $z_i$.
- $B$ sends ${-1, 0} -> z_1 -> z_2 -> dots -> z_k -> 0$ (or ${-1, 0} -> 0$ if $k = 0$) and fixes all other ring states.

This family unifies the two extremal 4-state automata of reset threshold $9$---Černý's $C_4$ ($m=4, k=0$, #link(<ref-cerny1964>)[[2]]) and the Černý--Pirická--Rosenauerová automaton $"CPR"_4$ ($m=3, k=1$, #link(<ref-cerny1971>)[[3]])---as well as the 5-state example $M(3, 2)$ of exact reset threshold $15$ (`CernyFour`, `CernyFive`, `Cerny.lean`).

For any nonempty proper subset $S subset.neq Q$, define its _extension length_
$ e(S) = min { |w| : |w^(-1) S| > |S| }. $

#theorem(title: "Extension-Length Classification")[
  For $m >= 3$, $k >= 1$, and every nonempty proper subset $S subset.neq Q$ of $M(m, k)$, we have $e(S) <= n + 2$, with equality $e(S) = n + 2$ if and only if $S = R union {z_1, dots, z_t}$ for some $0 <= t < k$ (`CernyBridge.Standard.extension_classification`). In particular, exactly $k$ subsets attain the worst-case extension length $n + 2$, and every subset missing at least one ring state satisfies $e(S) <= n$.
]

#proof-sketch[
  Write $P = S inter R$ and $T = S inter Z$. The formal proof decomposes into three regimes (`Cerny.ExtendFull`, `Cerny.ExtendLower`, `Cerny.ExtendWord`, all in namespace `CernyBridge.Standard`):
  + *Incomplete ring ($P != R$):* Choosing a minimal rotation aligning a missing ring state with $-1$ (and shifting a chain state or a ring state into position), `extend_incomplete` constructs an explicit extending word of length at most $n$, so $e(S) <= n$.
  + *Full ring with a chain gap ($P = R$, $S$ not a ring prefix):* Viewing $T$ as a binary membership string of length $k$, since $S$ is proper and not of the form $R union {z_1, dots, z_t}$, the string contains a `0` followed by a `1`. Applying `extend_gap` produces an extending word of length at most $n + 1$, so $e(S) <= n + 1$.
  + *Ring prefix ($S = R union {z_1, dots, z_t}$ with $0 <= t < k$):* On the upper side (`Cerny/ExtendFull.lean`), the formal proof constructs an explicit extending word of length $n + 2$, splitting into two cases: $B A^(m-1) B^k A B$ when $t = 0$, and $B A^(m-1) B A B^k$ (`spread m k 1`) when $1 <= t < k$. On the lower side (`Cerny/ExtendLower.lean`), tracking cumulative $A^(-1)$ rotations $rho$ in shifted coordinates (`CernyBridge.Standard.card_B_block`) shows that whenever $rho < m$, the full-ring hypothesis prevents any net cardinality increase, so every extending word requires at least $m$ copies of $A$. Independently, `few_B` tracks the chain queue across arbitrary interleaved rotations to show that recovering from the first `0`-pop and strictly exceeding $|S|$ requires at least $k + 2$ copies of $B$. Combining both bounds (`prefix_lower`) gives $e(S) >= m + k + 2 = n + 2$.
]

= Formalization Architecture and Verification

The Lean 4 package resides in `projects/cerny/lean/` and consists of 47 modules pinned to `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`. All modules compile cleanly under `lake build` with no `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

#figure(
  table(
    columns: (auto, 1fr),
    stroke: (x: none, y: 0.5pt + luma(160)),
    inset: 5pt,
    align: (left, left),
    table.header([*Module Group*], [*Files*]),
    [Root integration (1 file)], [`Cerny.lean` (imports all result groups and verifies $C_4$, $"CPR"_4$, and $M(3,2)$)],
    [Cubic bound (25 files)], [`Cerny/`: `Cubic`, `Strong`, `Reduction`, `Greedy`, `Potential`, `Compression`, `Envelope`, `SamplingScale`, `Sample`, `Packing`, `Threshold`, `Transport`, `BlockTransport`, `BlockCount`, `Expansion`, `Degree`, `Intervals`, `Return`, `Ranks`, `Rates`, `Rectangles`, `Edges`, `Labels`, `Atoms`, `Arrival`],
    [Canonical weights (3 files)], [`Cerny/`: `Mass`, `Canonical`, `MassExamples`],
    [Multi-layer bound (1 file)], [`Cerny/`: `Layers`],
    [Two-layer bounds (8 files)], [`Cerny/`: `TwoLayers`, `TwoLayerCycle`, `Weighted`, `Circle`, `Chain`, `Rotation`, `Exit`, `Budget`],
    [Standard family & extensions (9 files)], [`Cerny/`: `Standard`, `Extension`, `ExtendFull`, `ExtendLower`, `ExtendMoves`, `ExtendWord`, `Preimage`, `Four`, `Five`],
  ),
  caption: [Organization of the 47 Lean 4 modules in `projects/cerny/lean/`.],
)

To reproduce the formal verification, audit axioms, and rebuild this document from the repository root:
```sh
cd projects/cerny/lean
lake build
lake env lean --stdin <<'EOF'
import Cerny
#print axioms CernyCubic.uniform
#print axioms CernyMass.canonical_greatest
#print axioms CernyLayers.canonical_high_reset
#print axioms CernyMass.TwoLayers.System.short_reset
#print axioms CernyBridge.TwoLayerCycle.Family.canonical_reset
#print axioms CernyBridge.Standard.extension_classification
EOF
cd ../paper
typst compile cerny.typ cerny.pdf
```

#heading(numbering: none)[References]

#set par(first-line-indent: 0pt, hanging-indent: 2em)

\[1\] A. Borisov, _Breaking the $7/48 thin n^3$ Barrier for Synchronizing Automata_, Hexagon Math preprint `2611.00932v1`, November 2026. <ref-borisov>

\[2\] J. Černý, _Poznámka k homogénnym experimentom s konečnými automatmi_, Matematicko-fyzikálny časopis SAV *14* (1964), 208--216. <ref-cerny1964>

\[3\] J. Černý, A. Pirická, and B. Rosenauerová, _On directable automata_, Kybernetika *7* (1971), 289--298. <ref-cerny1971>

\[4\] P. Frankl, _An extremal problem for two families of sets_, European Journal of Combinatorics *3* (1982), 125--127. <ref-frankl>

\[5\] S. Hong, _A uniform $7/48$ cubic upper bound for reset thresholds_, Hexagon Math preprint `2611.00506v1`, November 2026. <ref-hong>

\[6\] J. Kari, _A counter example to a conjecture concerning synchronizing words in finite automata_, Bulletin of the EATCS *73* (2001), 146. <ref-kari>

\[7\] J.-E. Pin, _On two combinatorial problems arising from automata theory_, Annals of Discrete Mathematics *17* (1983), 535--548. <ref-pin>

\[8\] M. V. Volkov, _Synchronization of finite automata_, Russian Mathematical Surveys *77* (2022), no. 5, 819--891. <ref-volkov>
