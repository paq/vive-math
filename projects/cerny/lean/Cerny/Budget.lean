module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CernyBridge

open Finset

/-- Extra steps available at weight `w` when the cyclic part is empty or full.
Index `i` pairs `t = i + 2` (empty) with `t = i + 1` (full).
If `saveLow` is true, 1 step is saved in the former case; if false, in the latter. -/
def extra (m k : ℕ) (saveLow : Bool) (w : ℕ) : ℕ :=
  ∑ i ∈ range (k - 1),
    ((if w = 2 * (i + 2) then k - (i + 2) + (if saveLow then 0 else 1) else 0) +
     (if w = m + 2 * (i + 1) then i + (if saveLow then 1 else 0) else 0))

theorem low_extra {m k t : ℕ} (c : Bool) (ht : 2 ≤ t) (htk : t ≤ k) :
    k - t + (if c then 0 else 1) ≤ extra m k c (2 * t) := by
  have hi : t - 2 ∈ range (k - 1) := mem_range.mpr (by omega)
  unfold extra
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  rw [Nat.sub_add_cancel ht, ite_eq_left rfl]
  exact Nat.le_add_right _ _

theorem high_extra {m k t : ℕ} (c : Bool) (ht : 1 ≤ t) (htk : t < k) :
    (t - 1) + (if c then 1 else 0) ≤ extra m k c (m + 2 * t) := by
  have hi : t - 1 ∈ range (k - 1) := mem_range.mpr (by omega)
  unfold extra
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  rw [Nat.sub_add_cancel ht, ite_eq_left rfl]
  exact Nat.le_add_left _ _

private theorem sum_at_weight {a b t : ℕ} (ht : t ∈ Ico a b) (d : ℕ) :
    (∑ w ∈ Ico a b, if w = t then d else 0) = d := by
  rw [sum_eq_single_of_mem t ht]
  · exact ite_eq_left rfl
  · exact fun _ _ h => ite_eq_right h

/-- Total cost including the first 2 increments; each pair's extra cost is always `k - 1`. -/
theorem sum_budget {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (c : Bool) :
    2 * m + ∑ w ∈ Ico 4 (m + 2 * k), (m + extra m k c w) ≤ (m + k - 1) ^ 2 := by
  have hsum : ∑ w ∈ Ico 4 (m + 2 * k), extra m k c w = (k - 1) * (k - 1) := by
    unfold extra
    rw [sum_comm, sum_const_nat (m := k - 1), card_range]
    intro i hi
    have hi' := mem_range.mp hi
    have hl : 2 * (i + 2) ∈ Ico 4 (m + 2 * k) := mem_Ico.mpr (by omega)
    have hh : m + 2 * (i + 1) ∈ Ico 4 (m + 2 * k) := mem_Ico.mpr (by omega)
    rw [sum_add_distrib, sum_at_weight hl, sum_at_weight hh]
    cases c <;> simp <;> omega
  rw [sum_add_distrib, hsum, sum_const_nat (m := m) (fun _ _ => rfl), Nat.card_Ico]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3 + a + 2 * (1 + b) - 4 = a + 2 * b + 1 by omega,
    show 1 + b - 1 = b by omega, show 3 + a + (1 + b) - 1 = 3 + a + b by omega]
  exact le_of_eq (by ring)

end CernyBridge
