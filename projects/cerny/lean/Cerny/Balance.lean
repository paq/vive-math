module

public import Cerny.Distribution
public import Cerny.Widths

/-!
# Preimages with small weight change under every short word

We sum the change induced by a single word u over all small preimages and bound it via the dual condition.
When u is re-chosen per preimage, we bound the sum using the dimension of a common subspace.
Finally, we average over the probability distribution to select a word w having many preimages that satisfy the condition.
-/

@[expose] public section

namespace CernyProfile

open Finset
open scoped Classical
noncomputable section

variable {α Q : Type*} [Fintype Q] {M : DFA α Q} {a : ℝ} {x : Q → ℝ}
  {W : Finset (List α)} {p : List α → ℝ}

/-- Measures word length in units of the square of the number of states, and divides the squared weight change by that length.
Takes the value 0 on the empty word. -/
private def rate (M : DFA α Q) (x : Q → ℝ) (w : List α) (j : Q) (u : List α) : ℝ :=
  (push M w (push M u x) j - push M w x j)^2 * (Fintype.card Q : ℝ)^2 / u.length

/-- Measures the change of all small preimages using the same word u. -/
private theorem Dual.rate_sum (h : Dual M a x W p) (B : ℕ) (ha : 0 < a)
    {u : List α} (hu : a * u.length ≤ 1) :
    ∑ w ∈ W, p w * (∑ j ∈ light M B w, rate M x w j u) ≤
      (1 + 9*(B : ℝ))^3 * (a * (Fintype.card Q : ℝ)^2) := by
  let D := (1 + 9*(B : ℝ))^3
  let N := (Fintype.card Q : ℝ)^2
  have dp : 0 ≤ D := by unfold D; positivity
  have np : 0 ≤ N := by unfold N; positivity
  by_cases z : u.length = 0
  · simp only [rate, z, Nat.cast_zero, div_zero, sum_const_zero, mul_zero]
    positivity
  have up : 0 < (u.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  let F := D*N/u.length
  have fp : 0 ≤ F := by unfold F; positivity
  have row (w : List α) :
      ∑ j ∈ light M B w, rate M x w j u ≤
        F * ∑ j, gap (push M w x j) (push M w (push M u x) j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ (light M B w)) (fun j _ _ => gap_nonneg
        (push_nonneg M w (push_nonneg M u h.nonneg) j))) fp)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have step := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.light_square hu hj) np) up.le
    refine step.trans (le_of_eq ?_)
    unfold F D N
    ring
  calc
    _ ≤ F * ∑ w ∈ W, p w * ∑ j, gap (push M w x j) (push M w (push M u x) j) := by
      rw [mul_sum]
      exact sum_le_sum fun w hw =>
        (mul_le_mul_of_nonneg_left (row w) (h.prob w hw)).trans (le_of_eq (mul_left_comm _ _ _))
    _ ≤ F * (a * u.length) := mul_le_mul_of_nonneg_left (h.gap_budget u) fp
    _ = _ := by
      unfold F D N
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ up.ne']
      ring

/-- Each row is the indicator function of a preimage multiplied by the square root of its probability.
Each column vector is n-dimensional. -/
private theorem Dual.chosen_rates (h : Dual M a x W p) (B : ℕ) (ha : 0 < a)
    (chooseWord : List α → Q → List α)
    (cheap : ∀ w j, a * (chooseWord w j).length ≤ 1) :
    ∑ w ∈ W, p w * (∑ j ∈ light M B w, rate M x w j (chooseWord w j)) ≤
      (Fintype.card Q : ℝ) * ((1 + 9*(B : ℝ))^3 * (a * (Fintype.card Q : ℝ)^2)) := by
  let I := ↥W × Q
  let U := {u : List α // a * (u.length : ℝ) ≤ 1}
  let R (i : I) (z : Q) :=
    if i.2 ∈ light M B i.1.val then
      if z ∈ fiber M i.1.val i.2 then Real.sqrt (p i.1.val) else 0
    else 0
  let v (u : U) (z : Q) := (push M u.val x z - x z) *
    ((Fintype.card Q : ℝ) / Real.sqrt u.val.length)
  let pick (i : I) : U := ⟨chooseWord i.1.val i.2, cheap _ _⟩
  have coord (i : I) (u : U) :
      (∑ z, R i z * v u z)^2 =
      if i.2 ∈ light M B i.1.val then p i.1.val * rate M x i.1.val i.2 u.val else 0 := by
    by_cases hj : i.2 ∈ light M B i.1.val
    · have he : ∑ z, R i z * v u z = Real.sqrt (p i.1.val) *
          ((push M i.1.val (push M u.val x) i.2 - push M i.1.val x i.2) *
            ((Fintype.card Q : ℝ) / Real.sqrt u.val.length)) := by
        simp only [R, ite_eq_left hj, ite_mul, zero_mul, ← sum_filter,
          filter_mem_eq_inter, univ_inter, ← mul_sum]
        rw [← push_sub, push]
        unfold v
        rw [sum_mul]
      rw [ite_eq_left hj, he, mul_pow, Real.sq_sqrt (h.prob _ i.1.property),
        mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp only [rate, mul_div_assoc]
    · simp only [R, ite_eq_right hj, zero_mul, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
  have expand (d : List α → Q → List α) (select : I → U)
      (eq : ∀ i, (select i).val = d i.1.val i.2) :
      (∑ i, (∑ z, R i z * v (select i) z)^2) =
        ∑ w ∈ W, p w * (∑ j ∈ light M B w, rate M x w j (d w j)) := by
    rw [Fintype.sum_prod_type, ← sum_coe_sort W]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    simp only [coord, eq, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← expand chooseWord pick (fun _ => rfl)]
  refine CernyWidths.estimate R v pick (by positivity) (fun u => ?_)
  rw [expand (fun _ _ => u.val) (fun _ => u) (fun _ => rfl)]
  exact h.rate_sum B ha u.property

/-- Picks one witness word for each preimage violating the condition and bounds the average number of exceptions. -/
private theorem Dual.few_exceptions (h : Dual M a x W p) (B : ℕ) (ha : 0 < a)
    (D : ℝ) (bad : List α → Finset Q) (sub : ∀ w, bad w ⊆ light M B w)
    (fails : ∀ w, ∀ j ∈ bad w, ∃ u : List α, a * u.length ≤ 1 ∧ D < rate M x w j u) :
    D * (∑ w ∈ W, p w * ((bad w).card : ℝ)) ≤
      (Fintype.card Q : ℝ) * ((1 + 9*(B : ℝ))^3 * (a * (Fintype.card Q : ℝ)^2)) := by
  have ex (w : List α) (j : Q) :
      ∃ u : List α, a * u.length ≤ 1 ∧ (j ∈ bad w → D < rate M x w j u) := by
    by_cases hj : j ∈ bad w
    · obtain ⟨u, hu, hf⟩ := fails w j hj
      exact ⟨u, hu, fun _ => hf⟩
    · exact ⟨[], by simp, fun h' => False.elim (hj h')⟩
  choose pick cheap high using ex
  refine le_trans ?_ (h.chosen_rates B ha pick cheap)
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (h.prob w hw)
  calc
    _ = ∑ _ ∈ bad w, D := by simp [mul_comm]
    _ ≤ ∑ j ∈ bad w, rate M x w j (pick w j) := sum_le_sum fun j hj => (high w j hj).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sub w) fun _ _ _ => by unfold rate; positivity

/-- Constant depending only on K (independent of the number of states) used to upper-bound the weight change. -/
def balanceBound (K : ℕ) : ℕ := 96*K^2*(1 + 9*(12*K))^3

private lemma count_bad {K : ℕ} (hk : 1 ≤ K) {E n : ℝ} (l :
    (balanceBound K : ℝ) * E ≤ n * ((1 + 9*((12*K : ℕ) : ℝ))^3 * (4 * K))) :
    24*(K : ℝ) * E ≤ n := by
  have kp : 0 < (K : ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show 0 < (1 + 9*((12*K : ℕ) : ℝ))^3 * (4*K) by positivity)
  unfold balanceBound at l
  push_cast at l ⊢
  linarith only [l]

/-- Selects a word whose count of non-exceptional preimages is at least the average. -/
private lemma Dual.select_word (h : Dual M a x W p) (K : ℕ) (good bad : List α → Finset Q)
    (split : ∀ w, (good w).card + (bad w).card = (light M (12*K) w).card)
    (few : 24*(K : ℝ) * (∑ w ∈ W, p w * ((bad w).card : ℝ)) ≤ Fintype.card Q)
    (big : (Fintype.card Q : ℝ) ≤ 6 * (K : ℝ) * ∑ q, x q) :
    ∃ w ∈ W, Fintype.card Q ≤ 24*K*(good w).card := by
  have nonempty : W.Nonempty := by
    by_contra! he
    have ht := h.total
    simp [he] at ht
  obtain ⟨w, hw, top⟩ := exists_max_image W (fun v => (good v).card) nonempty
  have bound :
      (∑ v ∈ W, p v * ((light M (12*K) v).card : ℝ)) ≤
        (good w).card + ∑ v ∈ W, p v * ((bad v).card : ℝ) := by
    calc
      _ ≤ ∑ v ∈ W, p v * (((good w).card : ℝ) + (bad v).card) := by
        refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (h.prob v hv)
        rw [← split]
        exact_mod_cast Nat.add_le_add_right (top v hv) _
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, h.total, one_mul]
  have enough := h.many_light (12*K)
  push_cast at enough
  have count : (Fintype.card Q : ℝ) ≤ 24 * (K : ℝ) * (good w).card := by
    linarith only [big, few, enough, mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) K)]
  exact ⟨w, hw, by exact_mod_cast count⟩

/-- Assume the total weight placed on the states is at least n/(6K).
Then there is a single word w having at least n/(24K) preimages of size between 1 and 12K
whose weight changes little under prepending any short word. -/
theorem balance (M : DFA α Q) {x : Q → ℝ} {W : Finset (List α)} {p : List α → ℝ}
    (K : ℕ) (hk : 1 ≤ K) {a : ℝ} (ha : 0 < a)
    (scale : a * (Fintype.card Q : ℝ)^2 = 4 * (K : ℝ)) (h : Dual M a x W p)
    (big : (Fintype.card Q : ℝ) ≤ 6 * (K : ℝ) * ∑ q, x q) :
    ∃ w ∈ W, ∃ R : Finset Q, Fintype.card Q ≤ 24*K*R.card ∧
      ∀ q ∈ R, 1 ≤ (fiber M w q).card ∧ (fiber M w q).card ≤ 12*K ∧
        ∀ u : List α, 4*K*u.length ≤ Fintype.card Q ^ 2 →
          (push M w (push M u x) q - push M w x q)^2 * (Fintype.card Q : ℝ)^2 ≤
            (balanceBound K : ℝ) * u.length := by
  let test (w : List α) (j : Q) := ∀ u : List α, a * u.length ≤ 1 →
    rate M x w j u ≤ (balanceBound K : ℝ)
  let good (w : List α) := (light M (12*K) w).filter (test w)
  let bad (w : List α) := (light M (12*K) w).filter fun j => ¬ test w j
  have split (w) : (good w).card + (bad w).card = (light M (12*K) w).card :=
    card_filter_add_card_filter_not (test w)
  have fails (w) (j) (hj : j ∈ bad w) :
      ∃ u : List α, a * u.length ≤ 1 ∧ (balanceBound K : ℝ) < rate M x w j u := by
    have nh := (mem_filter.mp hj).2
    unfold test at nh
    push Not at nh
    exact nh
  have few := h.few_exceptions (12*K) ha _ bad (fun w => filter_subset _ _) fails
  rw [scale] at few
  obtain ⟨w, hw, count⟩ := h.select_word K good bad split (count_bad hk few) big
  refine ⟨w, hw, good w, count, ?_⟩
  intro j hj
  obtain ⟨size, pass⟩ := mem_filter.mp hj
  obtain ⟨lo, hi⟩ := mem_light.mp size
  refine ⟨lo, hi, ?_⟩
  intro u hu
  by_cases z : u.length = 0
  · simp [List.length_eq_zero_iff.mp z, push_nil]
  have up : 0 < (u.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have le : 4 * (K : ℝ) * u.length ≤ (Fintype.card Q : ℝ)^2 := by exact_mod_cast hu
  have np : 0 < (Fintype.card Q : ℝ)^2 := by
    have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
    positivity
  have cheap : a * u.length ≤ 1 := by
    apply le_of_mul_le_mul_left _ np
    rw [← mul_assoc, mul_comm _ a, scale, mul_one]
    exact le
  exact (div_le_iff₀ up).mp (pass u cheap)

end

end CernyProfile
