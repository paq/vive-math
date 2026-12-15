module

public import Cerny.Scale
public import Mathlib.Analysis.PSeries

/-!
# Improvement Operator Across Price Levels and Its Fixed Points

For the cost to remain positive, the per-level improvements as the price halves must have finite sum.
For finite automata, all per-level errors are collected into the quadratic term.
-/

@[expose] public section

namespace CernyPriceIteration

open Finset CernyScale CernyRanks CernyReturn CernyFixedDepth CernySparseCore
open scoped Classical

universe u v

/-- Tests that no positive values survive under the lower-bound function d.
    Bounds by d the increment required when advancing one level in the positive region. -/
def improve (d : ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  min (f i) (max 0 (f (i+1) - d i))

theorem monotone (d : ℕ → ℝ) : Monotone (improve d) := by
  intro f g h i
  exact min_le_min (h i) (max_le_max le_rfl (sub_le_sub (h (i+1)) le_rfl))

/-- Upper-bounds in finitely many steps the largest fixed point remaining when the sum stays below 1. -/
theorem iterate_bound (d : ℕ → ℝ) (f : ℕ → ℝ) (top : ∀ i, f i ≤ 1)
    (pos : ∀ i, 0 ≤ d i) (k i : ℕ) :
    (improve d)^[k] f i ≤ max 0 (1 - ∑ j ∈ range k, d (i+j)) := by
  induction k generalizing i with
  | zero => simpa using top i
  | succ k ih =>
    rw [Function.iterate_succ_apply',improve,sum_range_succ']
    refine (min_le_right _ _).trans (max_le (le_max_left _ _) ?_)
    have eq : (∑ j ∈ range k, d (i+(j+1))) = ∑ j ∈ range k, d (i+1+j) :=
      sum_congr rfl (fun j _ => by rw [show i+(j+1)=i+1+j by omega])
    rw [eq, Nat.add_zero]
    have a := ih (i+1)
    rcases le_max_iff.mp a with left|right
    · exact le_trans (by linarith [pos i] : _ ≤ (0:ℝ)) (le_max_left _ _)
    · exact le_trans (by linarith : _ ≤ 1 - ((∑ j ∈ range k, d (i+1+j)) + d i))
        (le_max_right _ _)

/-- When downward iteration requires divergent increments, each coordinate reaches 0 in finitely many steps. -/
theorem no_positive (d : ℕ → ℝ) (pos : ∀ i, 0 ≤ d i)
    (large : ∀ b : ℝ, ∃ k, b < ∑ j ∈ range k, d j)
    (f : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ f i) (top : ∀ i, f i ≤ 1)
    (fix : improve d f = f) : f = 0 := by
  funext i
  obtain ⟨k,hk⟩ := large (1 + ∑ j ∈ range i, d j)
  have h := hk.trans_le (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left k i)) (fun j _ _ => pos j))
  rw [sum_range_add] at h
  have up := iterate_bound d f top pos k i
  rw [Function.iterate_fixed fix, max_eq_left (by linarith)] at up
  exact le_antisymm up (nonneg i)

/-- Positive fixed point when the sum of increments is small. -/
theorem positive (d : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (pos : ∀ i, 0 ≤ d i)
    (small : ∀ k, a + ∑ j ∈ range k, d j ≤ 1) :
    ∃ f : ℕ → ℝ, (∀ i, a ≤ f i ∧ f i ≤ 1) ∧ improve d f = f := by
  let f (i : ℕ) := a + ∑ j ∈ range i, d j
  have lo (i : ℕ) : a ≤ f i := le_add_of_nonneg_right (sum_nonneg fun j _ => pos j)
  refine ⟨f,fun i => ⟨lo i,small i⟩,?_⟩
  funext i
  have eq : f (i+1) - d i = f i := by rw [show f (i+1) = f i + d i by
                                             simp [f,sum_range_succ,add_assoc],add_sub_cancel_right]
  rw [improve,eq,max_eq_right (ha.le.trans (lo i)),min_self]

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
local notation "n" => Fintype.card Q

/-- The two endpoint words may be chosen independently; A is the quadratic cost chosen after fixing the level. -/
def Signal (q : ℕ) (d A : ℝ) :=
  ∃ u z v : List α,
    2*d*(n:ℝ)^3 + slack M (2*q) u + slack M (2*q) v + 2*q*(z.length:ℝ) ≤
      (n:ℝ)^2 * distance M u z v + 2*A*(n:ℝ)^2

variable {M} {q j : ℕ} {d A : ℝ}

theorem Signal.bound (hit : Signal M q d A) :
    value M q + d*(n:ℝ)^3 ≤ value M (2*q) + A*(n:ℝ)^2 := by
  obtain ⟨u,z,v,h⟩ := hit
  have lim : 2*(value M q:ℝ) + (n:ℝ)^2*distance M u z v ≤
      2*(value M (2*q):ℝ) + slack M (2*q) u + slack M (2*q) v + 2*q*(z.length:ℝ) := by
    exact_mod_cast cost_end M q u z v
  linarith only [lim,h]

theorem signal_iff : Signal M q d A ↔
    value M q + d*(n:ℝ)^3 ≤ value M (2*q) + A*(n:ℝ)^2 := by
  refine ⟨Signal.bound,fun h => ?_⟩
  obtain ⟨w,hcut⟩ := sharp M q
  have eq : (n:ℝ)^2 * distance M w [] [] + 2*value M q =
      2*(value M (2*q):ℝ) + slack M (2*q) w + slack M (2*q) [] := by
    exact_mod_cast hcut w [] (by simp)
  refine ⟨w,[],[],?_⟩
  simp only [List.length_nil,Nat.cast_zero,mul_zero]
  linarith only [eq,h]

theorem from_opt {u v : List α} (hu : Opt M (2*q) u) (hv : Opt M (2*q) v)
    (z : List α) (size : 2*d*n ≤ (distance M u z v:ℝ))
    (cheap : (q:ℝ)*z.length ≤ A*(n:ℝ)^2) : Signal M q d A := by
  refine ⟨u,z,v,?_⟩
  rw [hu.zero,hv.zero,Nat.cast_zero]
  linarith only [cheap,mul_le_mul_of_nonneg_left size (sq_nonneg (n:ℝ))]

/-- Result of stepping the price k times; A may vary across levels. -/
theorem sum_bound {b k : ℕ} {d A : ℕ → ℝ}
    (hit : ∀ i < k, Signal M (b*2^i) (d i) (A i)) :
    value M b + (∑ i ∈ range k, d i)*(n:ℝ)^3 ≤
      value M (b*2^k) + (∑ i ∈ range k, A i)*(n:ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := (hit k (by omega)).bound
    rw [show b*2^(k+1) = 2*(b*2^k) by ring, sum_range_succ, sum_range_succ]
    linarith only [step,ih (fun i hi => hit i (by omega))]

/-- The initial price can be taken to be 2 for every automaton. -/
theorem coefficient (hs : Sync M) {k : ℕ} {d A : ℕ → ℝ}
    (hit : ∀ i < k, Signal M (2*2^i) (d i) (A i)) :
    ∃ w : List α, (w.length:ℝ) ≤
      (1 - ∑ i ∈ range k, d i)/2 * (n:ℝ)^3 +
        ((∑ i ∈ range k, A i) - 1)/2 * (n:ℝ)^2 ∧ ∃ p, ∀ x, M.evalFrom x w = p := by
  obtain ⟨w,reset,start⟩ := start hs (q := 2) le_rfl
  have eq : 2*(w.length:ℝ) + (n:ℝ)^2 = value M 2 := by exact_mod_cast start
  have bound : (value M (2*2^k):ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast cap M (2*2^k)
  exact ⟨w,by linarith only [sum_bound hit,eq,bound],reset⟩

/-- Fix j and test one optimal word whose remaining rank exceeds n/j.
    The error coefficient A and threshold N may depend on the level index i. -/
def Tests (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)
    (j : ℕ) (d : ℕ → ℝ) :=
  ∀ i : ℕ, ∃ (A : ℝ) (N : ℕ),
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∀ v, Opt M (2*(j*2^i)) v → Fintype.card Q < j * rest M v →
          Signal M (j*2^i) (d i) A

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}

/-- If finitely many increments sum to more than 1, counterexamples with coefficient 1/j have bounded size. -/
theorem finite_test {d : ℕ → ℝ} {k : ℕ} (tests : Tests F j d)
    (big : 1 < ∑ i ∈ range k, d i) : ¬ Unbounded F j := by
  intro bad
  unfold Tests at tests
  choose A N test using tests
  let D := (∑ i ∈ range k, d i) - 1
  have pos : 0 < D := sub_pos.mpr big
  obtain ⟨L,hL⟩ := exists_nat_gt ((∑ i ∈ range k, A i)/D)
  obtain ⟨α,Q,inst,M,mem,hs,large,slow⟩ := bad (max L ((range k).sup N))
  let _ : DecidableEq Q := Classical.decEq Q
  have hit (i : ℕ) (hi : i < k) : Signal M (j*2^i) (d i) (A i) := by
    obtain ⟨v,h⟩ := optimum M (2*(j*2^i))
    have bound : N i ≤ Fintype.card Q := (le_sup (f := N) (mem_range.mpr hi)).trans
      ((le_max_right _ _).trans large)
    apply test i M mem hs bound v h
    exact h.large hs slow (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right j (by positivity)))
  have all := sum_bound hit
  have limit : (value M (j*2^k):ℝ) ≤ (Fintype.card Q:ℝ)^3 := by
    exact_mod_cast cap M (j*2^k)
  have ln : (L:ℝ) ≤ Fintype.card Q := by exact_mod_cast (le_max_left _ _).trans large
  have hn : 0 < (Fintype.card Q:ℝ) := by
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
    exact_mod_cast this
  have fee := mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp (hL.trans_le ln))
    (pow_pos hn 2)
  unfold D at fee
  linarith only [all,limit,fee,Nat.cast_nonneg (α := ℝ) (value M j)]

theorem subcubic (h : ∀ j : ℕ, 0 < j → ∃ d : ℕ → ℝ,
    Tests F j d ∧ ∃ k, 1 < ∑ i ∈ range k, d i) : Subcubic F := by
  by_contra bad
  obtain ⟨j,hj,unb⟩ := slow_of_failure bad
  obtain ⟨d,tests,k,high⟩ := h j hj
  exact finite_test tests high unb

/-- The improvement step need not be constant across levels. -/
theorem harmonic (h : ∀ j : ℕ, 0 < j → ∃ c : ℝ, 0 < c ∧
    Tests F j (fun i => c/((i:ℝ)+1))) : Subcubic F := by
  apply subcubic
  intro j hj
  obtain ⟨c,pos,tests⟩ := h j hj
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (1/c))).exists
  refine ⟨_,tests,k,?_⟩
  simp only [div_eq_mul_inv,one_mul] at hk ⊢
  rw [← mul_sum,mul_comm]
  exact (div_lt_iff₀ pos).mp (by simpa only [div_eq_mul_inv,one_mul] using hk)

end CernyPriceIteration
