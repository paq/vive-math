module

public import Cerny.Coverage

/-!
# Weights Accumulated in Each Fiber of a Prefix

Multiply each vertex's independent-set membership frequency by total mass μ to form weights.
When shifted independent sets remain injective and independent under a common word,
each target vertex receives weight at most μ, and adjacent pairs have combined weight at most μ.
-/

@[expose] public section

namespace CernyFibreWeight

open Finset CernyExpansion CernyOscillation CernyCoverage

variable {I V : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
variable {A : I → Finset V} {Γ : V → Finset V} {f : V → V} {w : V → ℚ}
variable {μ a r q d : ℚ}

def weight (f : V → V) (w : V → ℚ) (z : V) :=
  ∑ x ∈ univ.filter (fun x => f x = z), w x

omit [Nonempty I] in
private theorem at_image (inj : ∀ i, Set.InjOn f ↑(A i)) (z : V) :
    weight f (fun x => μ*frequency A x) z = μ*frequency (fun i => (A i).image f) z := by
  have row (i : I) :
      ∑ x ∈ univ.filter (fun x => f x = z), incidence (A i) x =
        incidence ((A i).image f) z := by
    by_cases member : z ∈ (A i).image f
    · obtain ⟨x,hx,ez⟩ := mem_image.mp member
      rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,ez⟩),
        incidence,ite_eq_left hx,incidence,ite_eq_left member]
      intro y hy ne
      exact ite_eq_right fun hy' => ne (inj i hy' hx ((mem_filter.mp hy).2.trans ez.symm))
    rw [incidence,ite_eq_right member]
    exact sum_eq_zero fun x hx => ite_eq_right fun a =>
      member (mem_image.mpr ⟨x,a,(mem_filter.mp hx).2⟩)
  rw [weight,← mul_sum]
  unfold frequency
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp_rw [row]

theorem image_bounds (hp : 0 ≤ μ)
    (indep : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → f x ≠ f y ∧ f y ∉ Γ (f x))
    (loopless : ∀ v, v ∉ Γ v) :
    let k := weight f (fun x => μ*frequency A x)
    (∀ z, k z ≤ μ) ∧ (∀ x y, y ∈ Γ x → k x+k y ≤ μ) := by
  have inj (i : I) : Set.InjOn f ↑(A i) := fun x hx y hy eq =>
    Classical.byContradiction fun ne => (indep i x hx y hy ne).1 eq
  dsimp only
  constructor
  · intro z
    rw [at_image inj]
    have h : frequency (fun i => (A i).image f) z ≤ 1 := by
      apply avg_upper
      intro i
      unfold incidence
      split <;> norm_num
    exact mul_le_of_le_one_right hp h
  intro x y edge
  rw [at_image inj,at_image inj,← mul_add,frequency,frequency,← avg_add]
  apply mul_le_of_le_one_right hp
  apply avg_upper
  intro i
  have avoid : x ∈ (A i).image f → y ∉ (A i).image f := by
    intro hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have ne : u ≠ v := fun e => loopless (f u) (e.symm ▸ edge)
    exact (indep i u hu v hv ne).2 edge
  unfold incidence
  split_ifs <;> first | linarith | grind

end CernyFibreWeight
