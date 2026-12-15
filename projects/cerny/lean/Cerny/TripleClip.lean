module

public import Cerny.ManyInputs

/-!
# Bounding Independent Sets via Singleton-Fiber Counts

With weight cap b and clip width 3b−m/2, outputs with up to 3 preimages all obey the
same linear term. Adding the count of outputs with ≥ 4 preimages to the rank expresses
the estimate in the same quantities as the preceding interval.
-/

@[expose] public section

namespace CernyManyInputs

open Finset CernyExpansion CernyLinkExtrema CernyCutAverage CernyCoverage CernyOscillation
open CernyFibreWeight CernyThresholdSum CernySurvival
open scoped Classical

variable {V α : Type*} [Fintype V] [DecidableEq V] {M : DFA α V}
variable {G : V → Finset V} {J K : ℕ} {p e r a b h m : ℚ} {f : V → V}


theorem capacity (hr : 0 ≤ r) (sz : mass r (univ : Finset V) = m) (f : V → V) :
    mass r (many f) + mass r (univ.image f) ≤ m := by
  obtain ⟨P,lo,up,total,_⟩ := small_inputs f 1
  have eq : (many f).card + (few f 1).card = (univ.image f).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← sz,mass,mass,mass,← mul_add,← Nat.cast_add,card_univ]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hr

theorem many_half (hr : 0 ≤ r) (sz : mass r (univ : Finset V) = m) (f : V → V) :
    2*mass r (many f) ≤ m := by
  have sub : many f ⊆ univ.image f := sdiff_subset
  linarith only [capacity hr sz f,mass_mono hr sub]

theorem triple_sum (hr : 0 ≤ r) (hh : 0 ≤ h) (eq : h = 3*b-m/2)
    (hi : 3*b ≤ m) (w : V → ℚ) (up : ∀ x, w x ≤ b) (top : ∀ z, weight f w z ≤ m) :
    r * (∑ x, w x) ≤ mass r (univ.image f)*(m/2) + mass r (four f)*(m-3*b) +
      r * ∑ z ∈ univ.image f, trim h (weight f w z-m/2) := by
  let U := four f
  let Y := univ.image f
  let F := fun z => univ.filter (fun x => f x = z)
  have row (z : V) (_ : z ∈ univ) :
      weight f w z ≤ (if z ∈ Y then m/2 else 0) + (if z ∈ U then m-3*b else 0) +
        (if z ∈ Y then trim h (weight f w z-m/2) else 0) := by
    by_cases hit : z ∈ Y
    · simp only [hit,↓reduceIte]
      have l := trim_ge hh (weight f w z-m/2)
      rw [min_def] at l
      split
      next high => split at l <;> linarith only [l,hi,eq,top z]
      next small =>
        have t : (F z).card ≤ 3 := le_of_not_gt fun large =>
          small (mem_sdiff.mpr ⟨hit,fun h => large.not_ge (mem_filter.mp h).2⟩)
        have v : weight f w z ≤ (F z).card*b := by
          have l := sum_le_sum (s := F z) fun x _ => up x
          rw [sum_const,nsmul_eq_mul] at l
          exact l
        have n : (↑(F z).card : ℚ) ≤ 3 := by exact_mod_cast t
        have pos : 0 ≤ b := by linarith only [hi,hh,eq]
        split at l <;> linarith only [l,v,eq,mul_le_mul_of_nonneg_right n pos]
    have no : z ∉ U := fun h => hit (mem_sdiff.mp h).1
    have emp : F z = ∅ := eq_empty_of_forall_notMem fun x hx => hit
      (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    change (∑ x ∈ F z, w x) ≤ _
    simp [no,hit,emp]
  have sum : (∑ z, weight f w z) = ∑ x, w x := sum_fiberwise univ f w
  have l := mul_le_mul_of_nonneg_left (sum_le_sum row) hr
  simp only [sum_add_distrib,sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_add] at l
  unfold mass
  unfold Y U at l
  linarith only [l]

variable {I : Type*} [Fintype I] [Nonempty I] {q : ℚ}

theorem triple_discount (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p)
    (sz : mass r (univ : Finset V) = m) (hb : 3*b ≤ m)
    (eq : h = 3*b-m/2) (non : 0 ≤ h)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, m*frequency A x ≤ b)
    (ind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → f x ≠ f y ∧ f y ∉ G (f x))
    (loopless : ∀ v, v ∉ G v)
    (rank : mass r (univ.image f)+q ≤ m) (degree : q ≤ p) :
    m*a ≤ (m-3*b)*(mass r (univ.image f)+mass r (four f)) + h*(m-q+2/10^9) := by
  have pos : 0 ≤ m := sz ▸ mass_nonneg d.data.pos.le _
  let w := fun x => m*frequency A x
  have total : m*a ≤ r * ∑ x, w x := by
    unfold w
    rw [← mul_sum,mul_left_comm,integral_frequency]
    exact mul_le_mul_of_nonneg_left ((avg_const I _).symm.le.trans (avg_mono large)) pos
  have le := image_bounds pos ind loopless
  have row := triple_sum (f := f) d.data.pos.le non eq hb w freq le.1
  have lower (x y : V) (hy : y ∈ G x) :
      (weight f w x-m/2)+(weight f w y-m/2) ≤ 0 := by
    have l : weight f w x+weight f w y ≤ m := le.2 _ _ hy
    linarith only [l]
  let t := 2*mass r (univ.image f)-m+q
  have sum := clipped d deg non (univ.image f) (fun z => weight f w z-m/2) lower
    (by unfold t; linarith only [rank] : t ≤ mass r (univ.image f))
    (by rw [sz]; unfold t; linarith only [degree])
  unfold t at sum
  linarith only [total,sum,row,congrArg (fun z => z*mass r (univ.image f)) eq]

end CernyManyInputs
