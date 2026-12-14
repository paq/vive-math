module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card

/-!
# Covering Reachable Sets with Finitely Many Classes

Attach label ℓ w to the image of S under word w. Assume distinct labels remain distinct
under right-appending the same letter; this is only used up to words of length 2B plus 1 letter.
If every vertex reaches every vertex in 1 letter and the automaton is synchronizing, then
the images under words of length at most 2B with the same label as the empty word cover all states.
-/

@[expose] public section

namespace CernyLabels

open Finset
open scoped Classical

variable {α X C : Type*} {M : DFA α X} {S : Set X} {ℓ : List α → C}
variable {B i : ℕ} {x y : X} {c : C}

/-- Union of images of S under words of length at most i with label c. -/
def reached (M : DFA α X) (S : Set X) (ℓ : List α → C) (i : ℕ) (c : C) : Set X :=
  {y | ∃ w : List α, w.length ≤ i ∧ ℓ w = c ∧ ∃ s ∈ S, M.evalFrom s w = y}

/-- If right-appending the same letter gives equal labels, the original labels were equal. -/
def AppendReflectsEq (ℓ : List α → C) (i : ℕ) : Prop :=
  ∀ u v : List α, u.length ≤ i → v.length ≤ i →
    ∀ a : α, ℓ (u ++ [a]) = ℓ (v ++ [a]) → ℓ u = ℓ v

/-- Pick one representative word per label and right-append a to form an injection. -/
theorem card_append (h : AppendReflectsEq ℓ i) (a : α) {U V : Finset C}
    (lift : ∀ c ∈ U, ∃ w : List α, w.length ≤ i ∧ ℓ w = c ∧ ℓ (w ++ [a]) ∈ V) :
    U.card ≤ V.card := by
  let rep (c : ↥U) := Classical.choose (lift c.val c.property)
  have spec (c : ↥U) : (rep c).length ≤ i ∧ ℓ (rep c) = c.val ∧ ℓ (rep c ++ [a]) ∈ V :=
    Classical.choose_spec (lift c.val c.property)
  let f : ↥U → ↥V := fun c => ⟨ℓ (rep c ++ [a]), (spec c).2.2⟩
  apply card_le_card_of_injective (f := f)
  intro c d he
  apply Subtype.ext
  rw [← (spec c).2.1, ← (spec d).2.1]
  exact h _ _ (spec c).1 (spec d).1 a (congrArg Subtype.val he)

variable [Fintype C]

/-- Label set Lᵢ(x) of images containing vertex x. -/
noncomputable def labels (M : DFA α X) (S : Set X) (ℓ : List α → C) (i : ℕ) (x : X) :
    Finset C := univ.filter fun c => x ∈ reached M S ℓ i c

@[simp] theorem mem_labels : c ∈ labels M S ℓ i x ↔ x ∈ reached M S ℓ i c := by
  simp [labels]

theorem labels_mono {j : ℕ} (hij : i ≤ j) : labels M S ℓ i x ⊆ labels M S ℓ j x := by
  intro c hc
  obtain ⟨w, hw, e, hs⟩ := mem_labels.mp hc
  exact mem_labels.mpr ⟨w, hw.trans hij, e, hs⟩

theorem append_mem (a : α) (hc : c ∈ labels M S ℓ i x) :
    ∃ w : List α, w.length ≤ i ∧ ℓ w = c ∧
      ℓ (w ++ [a]) ∈ labels M S ℓ (i+1) (M.step x a) := by
  obtain ⟨w, hw, e, s, hs, rfl⟩ := mem_labels.mp hc
  refine ⟨w, hw, e, mem_labels.mpr ⟨w ++ [a], ?_, rfl, s, hs, ?_⟩⟩
  · simpa using Nat.succ_le_succ hw
  · exact M.evalFrom_append_singleton _ _ _

/-- Taking the union of two vertices' label sets does not decrease in size after applying the same letter. -/
theorem card_union_step (h : AppendReflectsEq ℓ B) (hi : i ≤ B) (a : α) (x y : X) :
    (labels M S ℓ i x ∪ labels M S ℓ i y).card ≤
      (labels M S ℓ (i+1) (M.step x a) ∪ labels M S ℓ (i+1) (M.step y a)).card := by
  apply card_append h a
  intro c hc
  rcases mem_union.mp hc with hx | hy
  · obtain ⟨w, hw, e, hw'⟩ := append_mem a hx
    exact ⟨w, hw.trans hi, e, mem_union_left _ hw'⟩
  · obtain ⟨w, hw, e, hw'⟩ := append_mem a hy
    exact ⟨w, hw.trans hi, e, mem_union_right _ hw'⟩

/-- Size comparison when every vertex can reach every vertex in 1 letter. -/
theorem card_step (h : AppendReflectsEq ℓ B) (hi : i ≤ B)
    (one : ∀ x y, ∃ a, M.step x a = y) (x y : X) :
    (labels M S ℓ i x).card ≤ (labels M S ℓ (i+1) y).card := by
  obtain ⟨a, rfl⟩ := one x y
  simpa using card_union_step (M := M) (S := S) h hi a x x

/-- Unless all vertices stabilize simultaneously, the lower bound increases by 1 every 2 steps at every vertex. -/
theorem stable_level (L : ℕ → X → Finset C) (hB : Fintype.card C ≤ B)
    (mono : ∀ j x, L j x ⊆ L (j+1) x)
    (step : ∀ j, j ≤ 2*B → ∀ x y, (L j x).card ≤ (L (j+1) y).card) :
    ∃ j ≤ 2*B, ∀ x, L j x = L (j+1) x := by
  by_contra! change
  have count (k : ℕ) (hk : k ≤ B) : ∀ x, k ≤ (L (2*k) x).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      obtain ⟨z, hz⟩ := change (2*k) (by omega)
      have lt : (L (2*k) z).card < (L (2*k+1) z).card :=
        lt_of_not_ge fun he => hz (eq_of_subset_of_card_le (mono _ _) he)
      intro x
      have le := step (2*k+1) (by omega) z x
      rw [show 2 * (k+1) = 2*k+1+1 by omega]
      exact (Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega) z) lt)).trans le
  obtain ⟨x, hx⟩ := change (2*B) le_rfl
  exact hx (eq_of_subset_of_card_le (mono _ _)
    ((card_le_univ _).trans (hB.trans (count B le_rfl x))))

/-- At a stabilized step, equal label sets after 1 letter imply equal label sets at the original 2 vertices. -/
theorem reflect_step (h : AppendReflectsEq ℓ B) (hi : i ≤ B)
    (one : ∀ x y, ∃ a, M.step x a = y)
    (stable : ∀ z, labels M S ℓ i z = labels M S ℓ (i+1) z) (a : α)
    (eq : labels M S ℓ i (M.step x a) = labels M S ℓ i (M.step y a)) :
    labels M S ℓ i x = labels M S ℓ i y := by
  have compare (u v : X) : (labels M S ℓ i u).card ≤ (labels M S ℓ i v).card := by
    rw [stable v]
    exact card_step h hi one u v
  have le := card_union_step (M := M) (S := S) h hi a x y
  rw [← stable, ← stable, eq, union_idempotent] at le
  exact (eq_of_subset_of_card_le subset_union_left (le.trans (compare _ x))).trans
    (eq_of_subset_of_card_le subset_union_right (le.trans (compare _ y))).symm

/-- Trace back along a reset word of arbitrary length without assuming anything about labels of long words. -/
theorem same_labels (h : AppendReflectsEq ℓ B) (hi : i ≤ B)
    (one : ∀ x y, ∃ a, M.step x a = y)
    (stable : ∀ z, labels M S ℓ i z = labels M S ℓ (i+1) z)
    (w : List α) (he : M.evalFrom x w = M.evalFrom y w) :
    labels M S ℓ i x = labels M S ℓ i y := by
  induction w generalizing x y with
  | nil => rw [show x = y from he]
  | cons a w ih => exact reflect_step h hi one stable a (ih he)

/-- Images of short words in the class of the empty word alone cover all states. -/
theorem initial_covers (hB : Fintype.card C ≤ B) (h : AppendReflectsEq ℓ (2*B))
    (one : ∀ x y, ∃ a, M.step x a = y)
    (sync : ∃ w : List α, ∃ z : X, ∀ x, M.evalFrom x w = z) (hs : S.Nonempty) :
    reached M S ℓ (2*B) (ℓ []) = Set.univ := by
  obtain ⟨j, hj, stable⟩ := stable_level (labels M S ℓ) hB
    (fun _ _ => labels_mono (Nat.le_succ _)) (fun _ hi => card_step h hi one)
  obtain ⟨s, hs⟩ := hs
  obtain ⟨w, z, hw⟩ := sync
  have hempty : ℓ [] ∈ labels M S ℓ j s :=
    mem_labels.mpr ⟨[], Nat.zero_le _, rfl, s, hs, rfl⟩
  apply Set.eq_univ_of_forall
  intro x
  have eq := same_labels h hj one stable w ((hw s).trans (hw x).symm)
  rw [eq] at hempty
  exact mem_labels.mp (labels_mono hj hempty)

end CernyLabels
