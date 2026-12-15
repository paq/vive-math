module

public import Cerny.CliqueGrowth
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Compression to a fixed fraction and the reset threshold

We bound the length needed to merge a pair by the number of unordered pairs.
We call the rank minus the final point the residual rank. Once the residual rank
is at most n/k, the remaining cost is at most n³/(2k).
We also treat the amortized cost of prepending or appending words to an existing word;
there is no need to rebuild the automaton after each compression step.
-/

@[expose] public section

namespace CernyFixedDepth

open Finset CernyThreshold CernyRanks CernyReturn
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q)

/-- The edges of a shortest path correspond to distinct 2-element sets. -/
theorem pair_bound (hs : Sync M) (x y : Q) :
    Merges M ((Fintype.card Q).choose 2) x y := by
  obtain ⟨w, q, hw⟩ := hs
  have ex : ∃ t, Merges M t x y := ⟨w.length, w, le_rfl, (hw x).trans (hw y).symm⟩
  have hit := Nat.find_spec ex
  by_cases h : Nat.find ex = 0
  · exact hit.mono (by omega)
  obtain ⟨P⟩ := shortestPath_exists hit (Nat.find_min ex (by omega))
  have bound : (univ : Finset (Fin (Nat.find ex))).card ≤
      (powersetCard 2 (univ : Finset Q)).card := by
    apply card_le_card_of_injOn P.edge _ P.unique.injOn
    intro i _
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (P.distinct i)⟩
  apply hit.mono
  simpa only [card_univ, Fintype.card_fin, card_powersetCard] using bound

theorem twice_pairs (n : ℕ) : 2 * n.choose 2 ≤ n^2 := by
  have eq : n.choose 2 * 2 = n*(n-1) := by simpa using Nat.choose_succ_right_eq n 1
  rw [mul_comm, eq, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

variable [DecidableEq Q]

/-- Additional cost required when the rank is at most r+1. -/
theorem finish (hs : Sync M) (S : Finset Q) (r : ℕ) (hr : S.card ≤ r+1) :
    ∃ w : List α, w.length ≤ r * (Fintype.card Q).choose 2 ∧ (run M S w).card ≤ 1 := by
  induction r generalizing S with
  | zero => exact ⟨[], Nat.zero_le _, by simpa [run] using hr⟩
  | succ r ih =>
    by_cases h : 1 < S.card
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨w,hw,smaller⟩ := drop_of_merge M hx hy ne (pair_bound M hs x y)
      obtain ⟨z,hz,one⟩ := ih (run M S w) (by omega)
      refine ⟨w ++ z, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · rwa [run_append]
    · exact ⟨[], Nat.zero_le _, by simpa [run] using le_of_not_gt h⟩

def rest (w : List α) := (states M w).card - 1

theorem after (hs : Sync M) (w : List α) :
    ∃ z : List α, z.length ≤ w.length + rest M w * (Fintype.card Q).choose 2 ∧
      ∃ q, ∀ x, M.evalFrom x z = q := by
  obtain ⟨t,len,one⟩ := finish M hs (states M w) (rest M w) (by unfold rest; omega)
  rw [states, ← run_append] at one
  refine ⟨w ++ t, by rw [List.length_append]; omega, M.evalFrom M.start (w ++ t), fun x => ?_⟩
  exact card_le_one_iff.mp one (mem_image_of_mem _ (mem_univ x))
    (mem_image_of_mem _ (mem_univ M.start))

/-- Specify the factor as a real number; δ may depend on n. -/
theorem fraction (hs : Sync M) (w : List α) {δ : ℝ}
    (small : (rest M w : ℝ) ≤ δ * (Fintype.card Q : ℝ)) :
    ∃ z : List α, (z.length : ℝ) ≤ w.length + δ/2 * (Fintype.card Q : ℝ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x z = q := by
  obtain ⟨z,hz,reset⟩ := after M hs w
  refine ⟨z, (Nat.cast_le (α := ℝ) |>.mpr hz).trans ?_, reset⟩
  rw [Nat.cast_add, Nat.cast_mul]
  apply add_le_add le_rfl
  have pairs : (2 : ℝ) * (Fintype.card Q).choose 2 ≤ (Fintype.card Q : ℝ)^2 := by
    exact_mod_cast twice_pairs (Fintype.card Q)
  linarith only [mul_le_mul_of_nonneg_left pairs (Nat.cast_nonneg (α := ℝ) (rest M w)),
    mul_le_mul_of_nonneg_right small (sq_nonneg (Fintype.card Q : ℝ))]

/-- Extend v on both sides to reduce the residual rank by at least 1, dividing the cost by the drop. -/
def Progress (q b : ℕ) (v : List α) : Prop :=
  ∃ l r : List α, rest M (l ++ v ++ r) < rest M v ∧
    q * (l.length + r.length) + b * rest M (l ++ v ++ r) ≤ b * rest M v

/-- The word length is paid for solely by the decrease from the initial residual rank n−1. -/
def Affordable (q b : ℕ) (v : List α) : Prop :=
  q * v.length + b * rest M v ≤ b * (Fintype.card Q - 1)

/-- Choose an affordable word of minimum residual rank.
Neither synchronizability nor strong connectivity is used here. -/
theorem terminal (q b : ℕ) :
    ∃ v : List α, Affordable M q b v ∧ ¬ Progress M q b v := by
  have ex : ∃ r, ∃ v, Affordable M q b v ∧ rest M v = r :=
    ⟨_, [], by simp [Affordable, rest, states, run], rfl⟩
  obtain ⟨v,paid,val⟩ := Nat.find_spec ex
  refine ⟨v,paid,?_⟩
  rintro ⟨l,r,lt,step⟩
  have ok : Affordable M q b (l ++ v ++ r) := by
    unfold Affordable at *
    rw [List.length_append, List.length_append]
    linarith only [paid,step]
  exact lt.not_ge (val.le.trans (Nat.find_min' ex ⟨_,ok,rfl⟩))

variable {M} {q b : ℕ} {v : List α}

/-- No cheap two-sided extension reduces the residual rank, including at the length boundary. -/
theorem frozen (stop : ¬ Progress M q b v) (l r : List α)
    (cheap : q * (l.length + r.length) ≤ b) :
    rest M v ≤ rest M (l ++ v ++ r) := by
  by_contra! lt
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at h
  exact stop ⟨l,r,lt,by omega⟩

/-- Any number of points may drop at once; the condition is imposed only on affordable images. -/
theorem compress_to (R : ℕ)
    (step : ∀ v, Affordable M q b v → R < rest M v → Progress M q b v) :
    ∃ w : List α, q*w.length ≤ b*(Fintype.card Q-1) ∧ rest M w ≤ R := by
  obtain ⟨w,paid,stop⟩ := terminal M q b
  exact ⟨w, (Nat.le_add_right _ _).trans paid, le_of_not_gt (fun h => stop (step w paid h))⟩

/-- Conversely, a single word producing a sufficiently small image can be appended to any large image. -/
theorem progress_of_word (w : List α)
    (smaller : rest M w < rest M v)
    (price : q*w.length + b*rest M w ≤ b*rest M v) :
    Progress M q b v := by
  have sub : states M (v ++ w) ⊆ states M w := by
    rw [states, run_append]
    exact image_mono _ (subset_univ _)
  have le : rest M (v ++ w) ≤ rest M w := Nat.sub_le_sub_right (card_le_card sub) 1
  refine ⟨[], w, le.trans_lt smaller, ?_⟩
  simpa only [List.nil_append, List.length_nil, zero_add] using
    (Nat.add_le_add_left (Nat.mul_le_mul_left b le) (q*w.length)).trans price

/-- Finite upper bound obtained by fixing the quadratic coefficient A. -/
theorem fixed_bound (hs : Sync M) (k A : ℕ) (hk : 0 < k)
    (step : let n := Fintype.card Q
            let price := n^2 + 2*k*A*n
            ∀ w, Affordable M (2*k) price w → n < k*rest M w → Progress M (2*k) price w) :
    ∃ w : List α, k*w.length ≤ (Fintype.card Q)^3 + k*A*(Fintype.card Q)^2 ∧
      ∃ z, ∀ x, M.evalFrom x w = z := by
  let n := Fintype.card Q
  let b := n^2 + 2*k*A*n
  obtain ⟨v,len,small⟩ := compress_to (M := M) (q := 2*k) (b := b) (n/k) (fun w paid h =>
    step w paid (by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp h))
  obtain ⟨w,hw,hw'⟩ := after M hs v
  have base : 2*k*v.length ≤ b*n := len.trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
  have rem : k*rest M v ≤ n := (Nat.mul_le_mul_left k small).trans (Nat.mul_div_le n k)
  have tail := Nat.mul_le_mul rem (twice_pairs n)
  refine ⟨w,?_,hw'⟩
  change k*w.length ≤ n^3+k*A*n^2
  change w.length ≤ v.length + rest M v * n.choose 2 at hw
  unfold b at base
  linarith only [base,tail,Nat.mul_le_mul_left k hw]

-- Fix a family F of automata, then choose constants independent of the state and alphabet sizes.
variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

def Subcubic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∃ w : List α, (w.length : ℝ) ≤ ε * (Fintype.card Q : ℝ)^3 ∧
          ∃ z, ∀ x, M.evalFrom x w = z

/-- For each k, the cost to reduce the residual rank to at most n/k is o(n³). -/
def Fractional : Prop :=
  ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∃ w : List α, (w.length : ℝ) ≤ η * (Fintype.card Q : ℝ)^3 ∧
          k * rest M w ≤ Fintype.card Q

/-- The cost to reduce the residual rank to at most n/k is O_k(n²). -/
def QuadraticFraction : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∃ w : List α, w.length ≤ A * (Fintype.card Q)^2 ∧ k * rest M w ≤ Fintype.card Q

/-- It suffices for the cost per point to be at most b(k,A,n)/q(k). -/
def Iteration (q : ℕ → ℕ) (b : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∀ w, Affordable M (q k) (b k A (Fintype.card Q)) w →
          Fintype.card Q < k * rest M w → Progress M (q k) (b k A (Fintype.card Q)) w

def LinearPrice := Iteration F (fun _ => 1) (fun _ A n => A*n)

def SmallPrice := Iteration F (fun k => 2*k) (fun k A n => n^2 + 2*k*A*n)

variable {F}

omit [Fintype Q] in
private theorem absorb {A n : ℕ} {η : ℝ} (pos : 0 < η) (large : (A : ℝ)/η ≤ n) :
    (A : ℝ)*n^2 ≤ η*(n : ℝ)^3 := by
  have a := (div_le_iff₀ pos).mp large
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (n:ℝ))]

theorem fractional_iff : Fractional F ↔ Subcubic F := by
  constructor
  · intro h ε he
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have kp : (0 : ℝ) < k := lt_trans (by positivity) hk
    obtain ⟨N,fix⟩ := h k (by exact_mod_cast kp) (ε/2) (by positivity)
    refine ⟨N,?_⟩
    intro α Q _ M mem hs large
    classical
    obtain ⟨v,time,rank⟩ := fix M mem hs large
    have small : (rest M v : ℝ) ≤ ε * (Fintype.card Q : ℝ) := by
      have r : (k : ℝ) * rest M v ≤ Fintype.card Q := by exact_mod_cast rank
      apply le_of_mul_le_mul_left _ kp
      linarith only [r, mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk.le)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))]
    obtain ⟨z,hz,reset⟩ := fraction M hs v small
    exact ⟨z, by linarith only [time,hz], reset⟩
  · intro h k _ η pos
    obtain ⟨N,fix⟩ := h η pos
    refine ⟨N,?_⟩
    intro α Q _ _ M mem hs large
    obtain ⟨w,time,z,reset⟩ := fix M mem hs large
    have one : (states M w).card ≤ 1 :=
      card_le_one_iff.mpr (by
        intro x y hx hy
        obtain ⟨a,_,rfl⟩ := mem_image.mp hx
        obtain ⟨b,_,rfl⟩ := mem_image.mp hy
        exact (reset a).trans (reset b).symm)
    exact ⟨w,time,by simp [rest, Nat.sub_eq_zero_of_le one]⟩

theorem QuadraticFraction.fractional (h : QuadraticFraction F) : Fractional F := by
  intro k hk η pos
  obtain ⟨A,N,fix⟩ := h k hk
  obtain ⟨N',hn⟩ := exists_nat_gt ((A:ℝ)/η)
  refine ⟨max N N',?_⟩
  intro α Q _ _ M mem hs large
  obtain ⟨n,n'⟩ := max_le_iff.mp large
  obtain ⟨w,len,rank⟩ := fix M mem hs n
  refine ⟨w,?_,rank⟩
  exact le_trans (by exact_mod_cast len : (w.length:ℝ) ≤ A*(Fintype.card Q:ℝ)^2)
    (absorb pos (hn.le.trans (Nat.cast_le.mpr n')))

/-- Fixed-fraction compression at quadratic cost is equivalent to iteration at linear amortized cost.
In the reverse direction, append a single word reaching half the target to any large image. -/
theorem linear_iff : LinearPrice F ↔ QuadraticFraction F := by
  constructor
  · intro h k hk
    obtain ⟨A,N,fix⟩ := h k hk
    refine ⟨A,N,?_⟩
    intro α Q _ _ M mem hs large
    let n := Fintype.card Q
    obtain ⟨w,len,small⟩ := compress_to (M := M) (q := 1) (b := A*n) (n/k) (fun v paid hi =>
      fix M mem hs large v paid (by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp hi))
    refine ⟨w,?_,(Nat.mul_le_mul_left k small).trans (Nat.mul_div_le n k)⟩
    simpa only [one_mul,mul_assoc,sq] using len.trans
      (Nat.mul_le_mul_left (A*n) (Nat.sub_le n 1))
  · intro h k hk
    obtain ⟨A,N,fix⟩ := h (2*k) (by omega)
    refine ⟨2*k*A,N,?_⟩
    intro α Q _ _ M mem hs large v _ big
    obtain ⟨w,len,small⟩ := fix M mem hs large
    have lt : rest M w < rest M v := by
      by_contra! no
      linarith only [small,big,Nat.mul_le_mul_left k no, Nat.zero_le (k*rest M w)]
    apply progress_of_word w lt
    have rank : Fintype.card Q + 2*k*rest M w ≤ 2*k*rest M v := by linarith only [big,small]
    linarith only [len,Nat.mul_le_mul_left (A*Fintype.card Q) rank]

/-- Fix k first; no uniform upper bound on A is assumed. -/
theorem small_iff : SmallPrice F ↔ Subcubic F := by
  constructor
  · intro h ε he
    obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
    have kp : (0 : ℝ) < k := lt_trans (by positivity) hk
    have pos : 0 < k := by exact_mod_cast kp
    obtain ⟨A,N,fix⟩ := h k pos
    obtain ⟨N',hn⟩ := exists_nat_gt ((A:ℝ)/(ε/2))
    refine ⟨max N N',?_⟩
    intro α Q _ M mem hs large
    classical
    obtain ⟨n,n'⟩ := max_le_iff.mp large
    obtain ⟨w,len,reset⟩ := fixed_bound hs k A pos (fix M mem hs n)
    have first : (k:ℝ)*w.length ≤ (Fintype.card Q:ℝ)^3 + k*A*(Fintype.card Q:ℝ)^2 := by
      exact_mod_cast len
    have rem := absorb (show 0 < ε/2 by positivity) (hn.le.trans (Nat.cast_le.mpr n'))
    refine ⟨w,le_of_mul_le_mul_left ?_ kp,reset⟩
    linarith only [first, mul_le_mul_of_nonneg_left rem kp.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk.le)
        (show 0 ≤ (Fintype.card Q : ℝ)^3 by positivity)]
  · intro h k hk
    have kp : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨N,fix⟩ := (fractional_iff.mpr h) (2*k) (by omega) (1/(4*(k:ℝ)^2)) (by positivity)
    refine ⟨0,N,?_⟩
    intro α Q _ _ M mem hs large v _ big
    obtain ⟨w,len,small⟩ := fix M mem hs large
    have lt : rest M w < rest M v := by
      by_contra! no
      linarith only [small,big,Nat.mul_le_mul_left k no, Nat.zero_le (k*rest M w)]
    apply progress_of_word w lt
    simp only [mul_zero,zero_mul,add_zero]
    have cost : 4*k^2*w.length ≤ (Fintype.card Q)^3 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at len
      exact_mod_cast len
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
    have rank : Fintype.card Q + 2*k*rest M w ≤ 2*k*rest M v := by linarith only [big,small]
    linarith only [cost,Nat.mul_le_mul_left (Fintype.card Q^2) rank]

/-- Choose the number of stages before the cost constant and state-count threshold; both may grow arbitrarily. -/
theorem geometric {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1)
    (h : ∀ i : ℕ, ∃ A N : ℕ,
       ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
         F α Q M → Sync M → N ≤ Fintype.card Q →
           ∃ w : List α, w.length ≤ A * (Fintype.card Q)^2 ∧
             (rest M w : ℝ) ≤ ρ^i * (Fintype.card Q : ℝ)) :
    QuadraticFraction F := by
  intro k hk
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/k by positivity) hρ.2
  obtain ⟨A,N,fix⟩ := h i
  refine ⟨A,N,?_⟩
  intro α Q _ _ M mem hs large
  obtain ⟨w,len,rank⟩ := fix M mem hs large
  have bound : (k : ℝ)*rest M w ≤ Fintype.card Q := by
    linarith only [mul_le_mul_of_nonneg_left rank pos.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mp hi.le)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))]
  exact ⟨w,len,by exact_mod_cast bound⟩

end CernyFixedDepth
