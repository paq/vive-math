module

public import Cerny.Profile
import Mathlib.Tactic.FieldSimp

/-!
# Image weights and small-preimage counts from the dual condition

We evaluate the two terms of the dual condition at the same state. Because the tangent slope appearing
in one term cancels against the other, the weight of every state is uniformly bounded.
Moreover, since the average of slope times weight is 0, we lower-bound the number of small preimages.
-/

@[expose] public section

namespace CernyProfile

open Finset
open scoped Classical
noncomputable section

variable {α Q : Type*} [Fintype Q] {M : DFA α Q} {a : ℝ} {x : Q → ℝ}
  {W : Finset (List α)} {p : List α → ℝ}

/-- Lower-bounds the deviation from the tangent line for larger values of t by a linear expression. -/
private lemma gap_linear {b t y : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hy : y ≤ t) :
    y - 8 + y * slope b ≤ gap b t := by
  have bp : 0 < 1 + b := by linarith
  have tp : 0 < 1 + t := by linarith
  have e : gap b t - (t - 8 + t * slope b) =
      4/(1+b)^2 + 8*b/(1+b) + 4/(1+t) := by
    unfold gap slope
    field_simp
    ring
  have hn : 0 ≤ gap b t - (t - 8 + t * slope b) := by rw [e]; positivity
  have hp : 0 ≤ 1 + slope b := by unfold slope; ring_nf; positivity
  linarith only [hn, mul_le_mul_of_nonneg_right hy hp]

variable (h : Dual M a x W p)
include h

/-- Retains only the contribution of a single state q in the linear term of the budget. -/
private theorem Dual.local_budget (u : List α) (q : Q) :
    (∑ w ∈ W, p w * ∑ j, gap (push M w x j) (push M w (push M u x) j)) ≤
      a * u.length + push M u x q *
        ∑ w ∈ W, p w * slope (push M w x (M.evalFrom q w)) := by
  let g (z : Q) := ∑ w ∈ W, p w * slope (push M w x (M.evalFrom z w))
  have e : (∑ w ∈ W, p w * ∑ z, push M u x z * slope (push M w x (M.evalFrom z w))) =
      ∑ z, push M u x z * g z := by
    simp only [g, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hle : -(push M u x q * g q) ≤ ∑ z, -(push M u x z * g z) :=
    single_le_sum (fun z _ => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (push_nonneg M u h.nonneg z) (h.unit z))) (mem_univ q)
  rw [sum_neg_distrib] at hle
  have hd := h.budget u
  rw [e] at hd
  exact (sub_le_iff_le_add.mp hd).trans (add_le_add le_rfl (neg_le_neg_iff.mp hle))

theorem Dual.gap_budget (u : List α) :
    (∑ w ∈ W, p w * ∑ j, gap (push M w x j) (push M w (push M u x) j)) ≤
      a * u.length :=
  (h.local_budget u M.start).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (push_nonneg M u h.nonneg M.start) (h.unit M.start)))

/-- After reading word u, the weight accumulated at any state is at most 8 + a|u|. -/
theorem Dual.push_bound (u : List α) (q : Q) : push M u x q ≤ 8 + a * u.length := by
  let y := push M u x
  have ny := push_nonneg M u h.nonneg
  let g (w : List α) := slope (push M w x (M.evalFrom q w))
  have hrow (w : List α) :
      y q - 8 + y q * g w ≤ ∑ j, gap (push M w x j) (push M w y j) :=
    (gap_linear (push_nonneg M w h.nonneg _) (push_nonneg M w ny _) (push_ge M w ny q)).trans
      (single_le_sum (fun j _ => gap_nonneg (push_nonneg M w ny j)) (mem_univ _))
  have avg : y q - 8 + y q * ∑ w ∈ W, p w * g w =
      ∑ w ∈ W, p w * (y q - 8 + y q * g w) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, h.total, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have hb := (avg.le.trans (sum_le_sum fun w hw =>
    mul_le_mul_of_nonneg_left (hrow w) (h.prob w hw))).trans (h.local_budget u q)
  change y q - 8 + y q * ∑ w ∈ W, p w * g w ≤
    a * u.length + y q * ∑ w ∈ W, p w * g w at hb
  change y q ≤ _
  linarith only [hb]

/-- The set of states whose preimage is nonempty and has size at most B. -/
def light (M : DFA α Q) (B : ℕ) (w : List α) : Finset Q :=
  univ.filter fun j => 1 ≤ (fiber M w j).card ∧ (fiber M w j).card ≤ B

omit h in
@[simp] theorem mem_light {w : List α} {B : ℕ} {j : Q} :
    j ∈ light M B w ↔ 1 ≤ (fiber M w j).card ∧ (fiber M w j).card ≤ B := by
  simp [light]

omit h in
private lemma mass_cap {b : ℝ} (hb : 0 ≤ b) : b * slope b + b ≤ 1 := by
  have bp : 0 < 1 + b := by linarith
  rw [slope, mul_sub, mul_one, sub_add_cancel, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (1 - b)]

private lemma Dual.light_row (B : ℕ) (w : List α) :
    (B : ℝ) * ((∑ j, push M w x j * slope (push M w x j)) + ∑ q, x q) ≤
      (Fintype.card Q : ℝ) + B * ((light M B w).card : ℝ) := by
  have rows (j : Q) :
      (B : ℝ) * (push M w x j * slope (push M w x j) + push M w x j) ≤
        ((fiber M w j).card : ℝ) + B * (if j ∈ light M B w then (1:ℝ) else 0) := by
    by_cases hz : (fiber M w j).card = 0
    · have he := card_eq_zero.mp hz
      simp [push, he]
    have hc := mul_le_mul_of_nonneg_left (mass_cap (push_nonneg M w h.nonneg j))
      (Nat.cast_nonneg (α := ℝ) B)
    rw [mul_one] at hc
    by_cases hl : j ∈ light M B w
    · rw [ite_eq_left hl, mul_one]
      exact hc.trans (le_add_of_nonneg_left (by positivity))
    · have hd : B ≤ (fiber M w j).card := by
        rw [mem_light] at hl
        omega
      rw [ite_eq_right hl, mul_zero, add_zero]
      exact hc.trans (by exact_mod_cast hd)
  have total : (∑ j, ((fiber M w j).card : ℝ)) = (Fintype.card Q : ℝ) := by
    have hv := sum_push M w (fun _ => 1)
    simpa [push] using hv
  have step := sum_le_sum (s := univ) fun j _ => rows j
  rw [← mul_sum, sum_add_distrib, sum_push, sum_add_distrib, total, ← mul_sum] at step
  simpa [light] using step

/-- States with large preimages are bounded via the sum of preimage cardinalities. At the remaining states,
the weight b times the slope plus b is at most 1. -/
theorem Dual.many_light (B : ℕ) :
    (B : ℝ) * ∑ q, x q ≤
      (Fintype.card Q : ℝ) + B * ∑ w ∈ W, p w * ((light M B w).card : ℝ) := by
  calc
    _ = ∑ w ∈ W, p w * ((B : ℝ) *
        ((∑ j, push M w x j * slope (push M w x j)) + ∑ q, x q)) := by
      rw [show (B : ℝ) * ∑ q, x q = B *
          ((∑ w ∈ W, p w * ∑ j, push M w x j * slope (push M w x j)) +
            (∑ w ∈ W, p w) * ∑ q, x q) by rw [h.tight, h.total, zero_add, one_mul]]
      rw [sum_mul, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ w ∈ W, p w * ((Fintype.card Q : ℝ) + B * ((light M B w).card : ℝ)) :=
      sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h.light_row B w) (h.prob w hw)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, h.total, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

/-- When the length cost is at most 1, every state has weight at most 9.
Consequently, on small preimages the deviation from the tangent dominates the squared weight change. -/
theorem Dual.light_square {u : List α} (hu : a * u.length ≤ 1)
    {B : ℕ} {w : List α} {j : Q} (hj : j ∈ light M B w) :
    (push M w (push M u x) j - push M w x j)^2 ≤
      (1 + 9*(B : ℝ))^3 * gap (push M w x j) (push M w (push M u x) j) := by
  have bound {v : List α} (hv : a * v.length ≤ 1) :
      push M w (push M v x) j ≤ 9 * B := by
    calc
      _ ≤ ∑ _ ∈ fiber M w j, (9:ℝ) :=
        sum_le_sum fun i _ => (h.push_bound v i).trans (by linarith only [hv])
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_light.mp hj).2) (by norm_num)
  have hb : push M w x j ≤ 9 * B := by
    simpa only [push_nil] using bound (v := []) (by simp)
  have hp := push_nonneg M w h.nonneg j
  have hq := push_nonneg M w (push_nonneg M u h.nonneg) j
  have hd : (1+push M w (push M u x) j) * (1+push M w x j)^2 ≤ (1+9*(B:ℝ))^3 := by
    rw [pow_succ' _ 2]
    exact mul_le_mul (by linarith only [bound hu])
      (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) 2)
      (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (gap_nonneg hq))
  unfold gap
  rw [mul_div_cancel₀ _ (by positivity)]
  nlinarith only [sq_nonneg (push M w (push M u x) j - push M w x j)]

end

end CernyProfile
