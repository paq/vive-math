module

public import Cerny.ManyInputs

/-!
# Rank Lower Bound from Integrality of Fiber Sizes

With total weight μa and per-vertex weight cap b, a vertex with m preimages receives
weight at most min(mb, μ). For μ/3 ≤ b ≤ μ/2, the line through m = 2 and m = 3
upper-bounds all positive integers m; retaining the gap 3b−μ at m = 1 jointly bounds
image size and the count of outputs with at least two preimages.
-/

@[expose] public section

namespace CernyOccupancy

open Finset CernyExpansion CernyOscillation CernyCoverage CernyFibreWeight CernyManyInputs

variable {I V : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
variable {r μ a b : ℚ} {f : V → V} {w : V → ℚ}

private theorem integer {m : ℕ} {t : ℚ} (lo : μ ≤ 3*b) (hi : 2*b ≤ μ)
    (cap : t ≤ μ) (up : t ≤ m*b) :
    t ≤ m*(μ-2*b) + (6*b-2*μ) := by
  by_cases h : m ≤ 2
  · linarith only [up,mul_nonneg (sub_nonneg.mpr (show (m:ℚ) ≤ 2 by exact_mod_cast h))
      (sub_nonneg.mpr lo)]
  have k : (3:ℚ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  linarith only [cap,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hi)]

theorem sharp (hr : 0 ≤ r) (size : mass r (univ : Finset V) = μ)
    (lo : μ ≤ 3*b) (hi : 2*b ≤ μ) (low : μ*a ≤ r * ∑ x, w x)
    (up : ∀ x, w x ≤ b) (cap : ∀ z, weight f w z ≤ μ) :
    μ*a ≤ μ*(μ-2*b) + (mass r (univ.image f)+mass r (many f))*(3*b-μ) := by
  let F := fun z => univ.filter fun x => f x = z
  have row (z : V) (_ : z ∈ univ) :
      weight f w z ≤ (F z).card*(μ-2*b) +
        (incidence (univ.image f) z + incidence (many f) z) * (3*b-μ) := by
    by_cases h : z ∈ univ.image f
    · have v := sum_le_sum (s := F z) fun y _ => up y
      rw [sum_const,nsmul_eq_mul] at v
      rw [show incidence (univ.image f) z = 1 from ite_eq_left h]
      by_cases hm : z ∈ many f
      · rw [show incidence (many f) z = 1 from ite_eq_left hm]
        exact (integer lo hi (cap z) v).trans_eq (by ring)
      have small : (F z).card ≤ 1 := by
        have l : z ∈ CernySurvival.few f 1 := of_not_not fun bad => hm (mem_sdiff.mpr ⟨h,bad⟩)
        exact (mem_filter.mp l).2
      rw [show incidence (many f) z = 0 from ite_eq_right hm]
      have le : ((F z).card:ℚ) ≤ 1 := by exact_mod_cast small
      change (∑ x ∈ F z, w x) ≤ _
      linarith only [v,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr le)]
    have nh : z ∉ many f := fun hm => h (mem_sdiff.mp hm).1
    have empty : F z = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h (mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩)
    change ∑ x ∈ F z, w x ≤ _
    simp [empty,incidence,h,nh]
  have card : (∑ z, ((F z).card:ℚ)) = (univ : Finset V).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise univ f (fun _ => (1:ℚ))
  have sum : (∑ z, weight f w z) = ∑ x, w x := sum_fiberwise univ f w
  have h := mul_le_mul_of_nonneg_left (sum_le_sum row) hr
  rw [sum,sum_add_distrib,← sum_mul,← sum_mul,card,mul_add,← mul_assoc,← mul_assoc r,
    sum_add_distrib,mul_add r (∑ z, incidence (univ.image f) z),
    integral_incidence,integral_incidence] at h
  unfold mass at size
  rw [size] at h
  exact low.trans h

theorem averaged_sharp (hr : 0 ≤ r) (size : mass r (univ : Finset V) = μ)
    (lo : μ ≤ 3*b) (hi : 2*b ≤ μ)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, μ*frequency A x ≤ b)
    (inj : ∀ i, Set.InjOn f ↑(A i)) :
    μ*a ≤ μ*(μ-2*b) + (mass r (univ.image f)+mass r (many f))*(3*b-μ) := by
  have pos : 0 ≤ μ := size ▸ mass_nonneg hr _
  apply sharp hr size lo hi _ freq
  · have ind (i : I) (x : V) (hx : x ∈ A i) (y : V) (hy : y ∈ A i) (ne : x ≠ y) :
        f x ≠ f y ∧ f y ∉ (∅ : Finset V) := ⟨fun e => ne (inj i hx hy e),notMem_empty _⟩
    exact (image_bounds (Γ := fun _ => ∅) pos ind notMem_empty).1
  · rw [← mul_sum,mul_left_comm,integral_frequency]
    exact mul_le_mul_of_nonneg_left ((avg_const I _).symm.le.trans (avg_mono large)) pos

theorem rank (hr : 0 ≤ r) (size : mass r (univ : Finset V) = μ)
    (lo : μ ≤ 3*b) (hi : 2*b ≤ μ) (low : μ*a ≤ r * ∑ x, w x)
    (up : ∀ x, w x ≤ b) (cap : ∀ z, weight f w z ≤ μ) :
    μ*a ≤ μ*(μ-2*b) + mass r (univ.image f)*(6*b-2*μ) := by
  have sm := mass_mono hr (show many f ⊆ univ.image f from sdiff_subset)
  linarith only [sharp hr size lo hi low up cap,
    mul_le_mul_of_nonneg_right sm (sub_nonneg.mpr lo)]

theorem averaged (hr : 0 ≤ r) (size : mass r (univ : Finset V) = μ)
    (lo : μ ≤ 3*b) (hi : 2*b ≤ μ)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, μ*frequency A x ≤ b)
    (inj : ∀ i, Set.InjOn f ↑(A i)) :
    μ*a ≤ μ*(μ-2*b) + mass r (univ.image f)*(6*b-2*μ) := by
  have sm := mass_mono hr (show many f ⊆ univ.image f from sdiff_subset)
  linarith only [averaged_sharp hr size lo hi A large freq inj,
    mul_le_mul_of_nonneg_right sm (sub_nonneg.mpr lo)]

end CernyOccupancy
