module

public import Cerny.Coverage

/-!
# Two-stage thresholds for near-independent sets

Collect into A all states whose neighborhood mass in S is at most τ⁴.
Choosing τ so that few states outside A lie close to S ensures that, for any short word's image,
states whose neighborhood mass in the image of A is at most τ are almost non-adjacent to one another.
-/

@[expose] public section

namespace CernySparseCover

open Finset CernyExpansion CernyLinkExtrema

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : V → Finset V} {r e p ρ δ τ : ℚ} {f : V → V}

def close (r : ℚ) (G : V → Finset V) (a : ℚ) (S : Finset V) :=
  univ.filter fun x => mass r (G x ∩ S) ≤ a

theorem mem_close {a : ℚ} {S : Finset V} {x : V} :
    x ∈ close r G a S ↔ mass r (G x ∩ S) ≤ a := by simp [close]

theorem close_mono (r : ℚ) (G : V → Finset V) {a b : ℚ} (le : a ≤ b) (S : Finset V) :
    close r G a S ⊆ close r G b S := fun _ h => mem_close.mpr ((mem_close.mp h).trans le)

theorem independent (hτ : 0 ≤ τ) (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, y ∉ G x) :
    S ⊆ close r G (τ^4) S := by
  intro x hx
  have empty : G x ∩ S = ∅ := eq_empty_of_forall_notMem fun y hy =>
    ind x hx y (mem_inter.mp hy).2 (mem_inter.mp hy).1
  apply mem_close.mpr
  simp [empty,mass,pow_nonneg hτ]

/-- Lower preservation of neighborhoods is obtained by applying upper preservation to the complement. -/
theorem reverse_row (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    (pr : Nearly G r e f) (x : V) (A : Finset V) :
    mass r (G x ∩ A) ≤ mass r (G (f x) ∩ A.image f) + 3*e := by
  have lost : mass r (univ \ univ.image f) ≤ e := by
    have h := mass_diff r univ (univ.image f)
    rw [univ_inter] at h
    linarith only [h,pr.loss univ]
  let U := G (f x) ∩ Aᶜ.image f
  let W := univ \ univ.image f
  have sub : G (f x) \ A.image f ⊆ U ∪ W := by
    intro y hy
    obtain ⟨hy,hf⟩ := mem_sdiff.mp hy
    by_cases h : y ∈ univ.image f
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_image_of_mem _
        (mem_compl.mpr fun ha => hf (mem_image_of_mem _ ha))⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have a : mass r (G (f x) \ A.image f) ≤ mass r U + e :=
    (mass_mono d.pos.le sub).trans (by
      change mass r W ≤ e at lost
      linarith only [mass_union r U W,lost,mass_nonneg d.pos.le (U ∩ W)])
  have b := pr.row x Aᶜ
  rw [← sdiff_eq_inter_compl] at b
  unfold U at a
  linarith only [a,b,d.degree (f x),hi x,mass_diff r (G x) A,mass_diff r (G (f x)) (A.image f)]

/-- Bounds how much of B lies outside the image of A. -/
theorem residue (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    (pr : Nearly G r e f) (ht : 3*e ≤ τ)
    (S A : Finset V) (sub : S ⊆ A)
    (thin : mass r (close r G (2*τ) S) ≤ mass r A + δ)
    (band : A ⊆ close r G (2*τ) S) :
    mass r (close r G τ (A.image f) \ A.image f) ≤ δ + 2*e := by
  let T := close r G (2*τ) S
  let B := close r G τ (A.image f)
  have cover : (B ∪ A.image f) ∩ univ.image f ⊆ T.image f := by
    intro y hy
    obtain ⟨h,h'⟩ := mem_inter.mp hy
    rcases mem_union.mp h with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      have a := reverse_row d hi pr x A
      have b := mass_mono d.pos.le (inter_subset_inter (Subset.refl (G x)) sub)
      exact mem_image_of_mem _ (mem_close.mpr (by linarith only [a,b,mem_close.mp h,ht]))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (band hx)
  have sm := (mass_mono d.pos.le cover).trans (mass_image d.pos.le _ _)
  have big := mass_mono d.pos.le (subset_univ (B ∪ A.image f ∪ univ.image f))
  change mass r T ≤ _ at thin
  change mass r (B \ A.image f) ≤ _
  linarith only [sm,thin,big,pr.loss univ,pr.loss A,
    mass_union r (B ∪ A.image f) (univ.image f),mass_union r B (A.image f),mass_diff r B (A.image f)]

theorem sparse (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    (pr : Nearly G r e f) (ht : 3*e ≤ τ) (small : τ ≤ δ)
    (S A : Finset V) (sub : S ⊆ A)
    (thin : mass r (close r G (2*τ) S) ≤ mass r A + δ)
    (band : A ⊆ close r G (2*τ) S) :
    let B := close r G τ (A.image f)
    ∀ x ∈ B, mass r (G x ∩ B) ≤ 3*δ := by
  intro B x hx
  have extra : mass r (B \ A.image f) ≤ δ + 2*e := residue d hi pr ht S A sub thin band
  have le := mass_mono d.pos.le (show (G x ∩ B) \ A.image f ⊆ B \ A.image f from
    sdiff_subset_sdiff inter_subset_right (Subset.refl _))
  have l := mass_mono d.pos.le (inter_subset_inter (inter_subset_left (s₁ := G x) (s₂ := B))
    (Subset.refl (A.image f)))
  linarith only [le,l,extra,mem_close.mp hx,mass_diff r (G x ∩ B) (A.image f),ht,small,d.error]

/-- Within S, states whose neighborhood mass in A exceeds τ² have total mass at most τ². -/
theorem retain (d : Data G r p e ρ 0) (ht : 0 < τ) (S : Finset V) :
    let A := close r G (τ^4) S
    mass r S ≤ mass r (S ∩ close r G (τ^2) A) + τ^2 := by
  intro A
  let T := S \ close r G (τ^2) A
  have a : mass r T * τ^2 ≤ links r G T A := links_lower d.pos.le _ _
    fun _ hx => (not_le.mp fun h => (mem_sdiff.mp hx).2 (mem_close.mpr h)).le
  have u : links r G A T ≤ mass r A * τ^4 := links_upper d.pos.le _ _ fun x hx =>
    (mass_mono d.pos.le (inter_subset_inter (Subset.refl (G x)) sdiff_subset)).trans (mem_close.mp hx)
  rw [links_flip d.sym] at u
  have small : mass r T ≤ τ^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < τ^2 by positivity)
    linarith only [a,u,mul_le_mul_of_nonneg_right
      ((mass_mono d.pos.le (subset_univ A)).trans d.total) (pow_nonneg ht.le 4)]
  linarith only [mass_diff r S (close r G (τ^2) A),small]

end CernySparseCover
