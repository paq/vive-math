module

public import Cerny.Rectangles
public import Cerny.Labels

/-!
# Action by short words and synchronizability

Suppose the original automaton has n states. Treat words of length less than n as single letters,
composed with state maps before and after. We show that the resulting automaton is also synchronizing.
In particular, this applies on the image X of a word v by following a short word with v to return to X.
-/

@[expose] public section

namespace CernyReturn

open Finset
open scoped Classical

variable {α Q X : Type*} [Fintype Q] (M : DFA α Q)

def Sync {β P : Type*} (N : DFA β P) : Prop :=
  ∃ w : List β, ∃ p : P, ∀ x, N.evalFrom x w = p

/-- Split a shortest word that changes the sum from 0 at each position. -/
theorem short_detect (T : Finset X) (ι : X → Q) (f : Q → ℚ)
    (hit : ∃ w : List α, ∑ x ∈ T, f (M.evalFrom (ι x) w) ≠ 0) :
    ∃ w : List α, w.length < Fintype.card Q ∧ ∑ x ∈ T, f (M.evalFrom (ι x) w) ≠ 0 := by
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ ∑ x ∈ T, f (M.evalFrom (ι x) w) ≠ 0
  have hp : ∃ k, P k := by
    obtain ⟨w, hw⟩ := hit
    exact ⟨w.length, w, rfl, hw⟩
  obtain ⟨w, hw, hn⟩ := Nat.find_spec hp
  let suffix (j : Fin (w.length + 1)) (q : Q) := f (M.evalFrom q (w.drop j.val))
  let test (i : Fin (w.length + 1)) (g : Q → ℚ) :=
    ∑ x ∈ T, g (M.evalFrom (ι x) (w.take i.val))
  let coord (q : Q) (g : Q → ℚ) := g q
  have calc_test (i j : Fin (w.length + 1)) :
      test i (suffix j) = ∑ x ∈ T, f (M.evalFrom (ι x) (w.take i.val ++ w.drop j.val)) := by
    simp only [test, suffix, DFA.evalFrom_of_append]
  refine ⟨w, ?_, hn⟩
  apply CernyRectangles.triangular_bound suffix test coord
  · intro i
    simpa only [calc_test, List.take_append_drop] using hn
  · intro i j hij
    rw [calc_test]
    by_contra h
    have hlt : (w.take i.val ++ w.drop j.val).length < Nat.find hp := by
      rw [List.length_append, List.length_take, List.length_drop]
      omega
    exact Nat.find_min hp hlt ⟨_, rfl, h⟩
  · intro i
    have he : test i = ∑ x ∈ T, coord (M.evalFrom (ι x) (w.take i.val)) := by
      funext g
      simp only [test, coord, Finset.sum_apply]
    rw [he]
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨_, rfl⟩

/-- Specify the original word represented by a single letter, including the empty word. -/
abbrev Short (α Q : Type*) [Fintype Q] := {u : List α // u.length < Fintype.card Q}

def machine (ι : X → Q) (π : Q → X) : DFA (Short α Q) X where
  step x u := π (M.evalFrom (ι x) u.val)
  start := π M.start
  accept := ∅

theorem one_step (ι : X → Q) (π : Q → X) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) :
    ∀ x y, ∃ a, (machine M ι π).step x a = y := by
  intro x y
  obtain ⟨q, rfl⟩ := onto y
  obtain ⟨w, hw⟩ := sc (ι x) q
  obtain ⟨u, hu, hit⟩ :=
    short_detect M {x} ι (fun z => if z = q then 1 else 0) ⟨w, by simp [hw]⟩
  have hq : M.evalFrom (ι x) u = q := by simpa using hit
  exact ⟨⟨u, hu⟩, congrArg π hq⟩

variable [Fintype X]

noncomputable def imageSet {β : Type*} (N : DFA β X) (w : List β) :=
  univ.image fun x => N.evalFrom x w

/-- Applying any letter to a minimal image Z and returning by the same word induces a permutation of Z. -/
theorem least_image {β : Type*} (N : DFA β X) :
    ∃ g, ∀ a : β,
      (imageSet N g).image (fun x => N.evalFrom (N.step x a) g) = imageSet N g ∧
      Set.InjOn (fun x => N.evalFrom (N.step x a) g) ↑(imageSet N g) := by
  let P (k : ℕ) := ∃ w, (imageSet N w).card = k
  have ex : ∃ k, P k := ⟨_, [], rfl⟩
  obtain ⟨g, hg⟩ := Nat.find_spec ex
  refine ⟨g, fun a => ?_⟩
  let S := imageSet N g
  let h (x : X) := N.evalFrom (N.step x a) g
  have eq : S.image h = imageSet N (g ++ [a] ++ g) := by
    simp only [S, h, imageSet, image_image, Function.comp_def, DFA.evalFrom_of_append,
      DFA.evalFrom_singleton]
  have low : S.card ≤ (S.image h).card := by
    rw [eq]
    exact hg.le.trans (Nat.find_min' ex ⟨_, rfl⟩)
  have sub : S.image h ⊆ S := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨N.step x a, mem_univ _, rfl⟩
  exact ⟨eq_of_subset_of_card_le sub low,
    card_image_iff.mp (le_antisymm card_image_le low)⟩

/-- Neither of the two state-transfer maps is assumed injective or surjective. -/
theorem sync (ι : X → Q) (π : Q → X) (hs : Sync M) :
    Sync (machine M ι π) := by
  let N := machine M ι π
  obtain ⟨g, hg⟩ := least_image N
  let Z := imageSet N g
  let z := N.evalFrom N.start g
  have hz : z ∈ Z := mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hp : 0 < Z.card := card_pos.mpr ⟨z, hz⟩
  suffices Z.card = 1 by
    refine ⟨g, z, fun x => ?_⟩
    have hx : N.evalFrom x g ∈ Z := mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hz) (by simp [this])
    rwa [← he, mem_singleton] at hx
  by_contra hne
  let weight (x : X) : ℚ := (if x = z then (Z.card : ℚ) else 0) - 1
  have hzero : ∑ x ∈ Z, weight x = 0 := by
    simp [weight, sum_sub_distrib, hz]
  have hpos (x : X) : weight x ≠ 0 := by
    by_cases h : x = z
    · simp only [weight, ite_eq_left h, ne_eq, sub_eq_zero]
      exact_mod_cast hne
    · simp [weight, h]
  let f (q : Q) := weight (N.evalFrom (π q) g)
  obtain ⟨v, q, hv⟩ := hs
  have hit : ∑ x ∈ Z, f (M.evalFrom (ι x) v) ≠ 0 := by
    simp only [hv, sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hp.ne') (hpos _)
  obtain ⟨u, hu, h⟩ := short_detect M Z ι f ⟨v, hit⟩
  obtain ⟨same, inj⟩ := hg ⟨u, hu⟩
  have he := sum_image (f := weight) inj
  rw [same] at he
  exact h (he.symm.trans hzero)

end CernyReturn
