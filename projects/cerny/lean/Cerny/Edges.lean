module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Number of Edges Between Two Sets

Let G x be the neighborhood of vertex x. Weight each vertex by r and each ordered edge by r².
The same definition applies even when sets A and B overlap.
-/

@[expose] public section

namespace CernyExpansion
open Finset

variable {V : Type*} [DecidableEq V] {G : V → Finset V} {r : ℚ}

def mass (r : ℚ) (A : Finset V) : ℚ := r * A.card

def links (r : ℚ) (G : V → Finset V) (A B : Finset V) : ℚ :=
  r * ∑ x ∈ A, mass r (G x ∩ B)

omit [DecidableEq V] in
theorem mass_nonneg (hr : 0 ≤ r) (A : Finset V) : 0 ≤ mass r A :=
  mul_nonneg hr (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem mass_mono (hr : 0 ≤ r) {A B : Finset V} (h : A ⊆ B) : mass r A ≤ mass r B :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) hr

theorem mass_union (r : ℚ) (A B : Finset V) :
    mass r (A ∪ B) + mass r (A ∩ B) = mass r A + mass r B := by
  unfold mass
  rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, card_union_add_card_inter]

theorem mass_diff (r : ℚ) (A B : Finset V) :
    mass r (A \ B) + mass r (A ∩ B) = mass r A := by
  unfold mass
  rw [← mul_add, ← Nat.cast_add, card_sdiff_add_card_inter]

theorem mass_image (hr : 0 ≤ r) (f : V → V) (A : Finset V) :
    mass r (A.image f) ≤ mass r A :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hr

theorem mass_image_inter (hr : 0 ≤ r) (f : V → V) {e : ℚ}
    (loss : ∀ A : Finset V, mass r A ≤ mass r (A.image f) + e) (A B : Finset V) :
    mass r (A.image f ∩ B.image f) ≤ mass r (A ∩ B) + e := by
  have hl := loss (A ∪ B)
  rw [image_union] at hl
  linarith only [hl, mass_union r A B, mass_union r (A.image f) (B.image f),
    mass_image hr f A, mass_image hr f B]

theorem links_nonneg (hr : 0 ≤ r) (G : V → Finset V) (A B : Finset V) : 0 ≤ links r G A B :=
  mul_nonneg hr (sum_nonneg fun _ _ => mass_nonneg hr _)

theorem links_flip (sym : ∀ x y, y ∈ G x ↔ x ∈ G y) (A B : Finset V) :
    links r G A B = links r G B A := by
  have inner (x : V) (S : Finset V) :
      mass r (G x ∩ S) = ∑ y ∈ S, if y ∈ G x then r else 0 := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm S, mul_comm]
    rfl
  simp only [links, inner]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [sym x y]

theorem links_lower (hr : 0 ≤ r) {d : ℚ} (A B : Finset V)
    (h : ∀ x ∈ A, d ≤ mass r (G x ∩ B)) : mass r A * d ≤ links r G A B := by
  simpa only [links, mass, sum_const, nsmul_eq_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (sum_le_sum h) hr

theorem links_upper (hr : 0 ≤ r) {d : ℚ} (A B : Finset V)
    (h : ∀ x ∈ A, mass r (G x ∩ B) ≤ d) : links r G A B ≤ mass r A * d := by
  simpa only [links, mass, sum_const, nsmul_eq_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (sum_le_sum h) hr

theorem links_image (hr : 0 ≤ r) (f : V → V) {e : ℚ} (A B : Finset V)
    (row : ∀ x, mass r (G (f x) ∩ B.image f) ≤ mass r (G x ∩ B) + e) :
    links r G (A.image f) (B.image f) ≤ links r G A B + mass r A * e := by
  have h : ∑ y ∈ A.image f, mass r (G y ∩ B.image f) ≤
      ∑ x ∈ A, (mass r (G x ∩ B) + e) :=
    (sum_image_le_of_nonneg fun _ _ => mass_nonneg hr _).trans (sum_le_sum fun x _ => row x)
  simpa only [links, mass, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, mul_assoc] using
    mul_le_mul_of_nonneg_left h hr

/-- Pairing intersections with unions in opposite order does not increase the total edges across the two pairs. -/
theorem uncross (hr : 0 ≤ r) (G : V → Finset V) (A B C D : Finset V) :
    links r G (A ∩ C) (B ∪ D) + links r G (A ∪ C) (B ∩ D) ≤
    links r G A B + links r G C D := by
  let F (S T : Finset V) (x : V) := if x ∈ S then mass r (G x ∩ T) else 0
  have expand (S T : Finset V) (h : S ⊆ A ∪ C) :
      links r G S T = r * ∑ x ∈ A ∪ C, F S T x := by
    simp only [links, F, sum_ite_mem, inter_eq_right.mpr h]
  rw [expand _ _ (inter_subset_left.trans subset_union_left), expand _ _ (Subset.refl _),
      expand _ _ subset_union_left, expand _ _ subset_union_right, ← mul_add, ← mul_add,
      ← sum_add_distrib, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hr
  refine sum_le_sum fun x hx => ?_
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C
  · simpa only [F, mem_inter, mem_union, ha, hc, and_self, or_self, ite_true,
      inter_union_distrib_left, inter_inter_distrib_left (G x) B D] using
      (mass_union r (G x ∩ B) (G x ∩ D)).le
  · simp only [F, mem_inter, mem_union, ha, hc, and_false, true_or, ite_false, ite_true,
      zero_add, add_zero]
    exact mass_mono hr (inter_subset_inter (Subset.refl _) inter_subset_left)
  · simp only [F, mem_inter, mem_union, ha, hc, false_and, or_true, ite_false, ite_true, zero_add]
    exact mass_mono hr (inter_subset_inter (Subset.refl _) inter_subset_right)
  · simp [ha, hc] at hx

variable [Fintype V]

theorem upper_of_sparse (hr : 0 ≤ r) {d l : ℚ}
    (deg : ∀ x, d ≤ mass r (G x)) {A B : Finset V}
    (ha : 1 ≤ mass r A) (sparse : links r G A B ≤ l) :
    d + mass r B ≤ mass r (univ : Finset V) + l := by
  have lp := le_trans (links_nonneg hr _ _ _) sparse
  by_contra! h
  let t := d + mass r B - mass r (univ : Finset V)
  have ht : l < t := by unfold t; linarith
  have low : mass r A * t ≤ links r G A B := by
    apply links_lower hr
    intro x _
    unfold t
    linarith only [deg x, mass_union r (G x) B, mass_mono hr (subset_univ (G x ∪ B))]
  exact ht.not_ge ((le_mul_of_one_le_left (lp.trans ht.le) ha).trans (low.trans sparse))

end CernyExpansion
