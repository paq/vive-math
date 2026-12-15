module

public import Cerny.ManyInputs

/-!
# Weight Deficit During Rank Drop

Let total mass be m and input weight cap b with m/3 ≤ b ≤ m/2.
Measure the signed overflow of output weight W outside [b, m−b] clipped to width 3b−m;
the same linear formula bounds the deficit for fibers of size 1, 2, or 3.
Since no edges connect the two threshold regions, deficit is proportional to min(rank drop, min degree).
-/

@[expose] public section

namespace CernyManyInputs

open Finset CernyExpansion CernyLinkExtrema CernyCutAverage CernyCoverage CernyOscillation
open CernyFibreWeight CernyThresholdSum
open scoped Classical

variable {m b h z y : ℚ}

def excessWeight (m b z : ℚ) := max 0 (z-(m-b))-max 0 (b-z)

theorem excess_edge (le : z+y ≤ m) :
    excessWeight m b z + excessWeight m b y ≤ 0 := by
  have a := max_le_max (le_refl (0:ℚ)) (show z-(m-b) ≤ b-y by linarith)
  have d := max_le_max (le_refl (0:ℚ)) (show y-(m-b) ≤ b-z by linarith)
  unfold excessWeight
  linarith only [a,d]

private theorem loss_row {n : ℕ} (size : 1 ≤ n) (cap : z ≤ m) (wt : z ≤ n*b)
    (lo : 0 ≤ h) (eq : h = 3*b-m) (hi : 2*b ≤ m) :
    z ≤ n*(b-h)+h + trim h (excessWeight m b z) := by
  have pos : 0 ≤ b-h := by linarith
  have l := trim_ge lo (excessWeight m b z)
  rw [min_def] at l
  split at l
  · rcases le_total n 2 with small|large
    · have up : (n:ℚ) ≤ 2 := by exact_mod_cast small
      linarith only [wt,l,mul_le_mul_of_nonneg_right up lo]
    rcases large.eq_or_lt with rfl|gt
    · norm_num at *
      linarith
    have big : (3:ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith only [l,cap,eq,mul_le_mul_of_nonneg_right big pos]
  rcases size.eq_or_lt with rfl|large
  · push_cast at wt ⊢
    have low : z-b ≤ excessWeight m b z := by
      unfold excessWeight
      rw [max_eq_right (show 0 ≤ b-z by linarith)]
      linarith only [le_max_left 0 (z-(m-b))]
    linarith
  have big : (2:ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have low : z-(m-b) ≤ excessWeight m b z := by
    unfold excessWeight
    rw [max_def 0 (b-z)]
    split
    · linarith only [le_max_left 0 (z-(m-b)),hi]
    linarith only [le_max_right 0 (z-(m-b))]
  linarith only [l,low,eq,mul_le_mul_of_nonneg_right big pos]

variable {V α : Type*} [Fintype V] [DecidableEq V] {M : DFA α V}
variable {G : V → Finset V} {J K : ℕ} {p e r a q : ℚ} {f : V → V}

theorem loss_sum (hr : 0 ≤ r) (sz : mass r (univ : Finset V) = m)
    (lo : 0 ≤ h) (eq : h = 3*b-m) (hi : 2*b ≤ m)
    (w : V → ℚ) (up : ∀ x, w x ≤ b) (top : ∀ z, weight f w z ≤ m) :
    r * (∑ x, w x) ≤ m*(b-h) + mass r (univ.image f)*h +
      r * ∑ z ∈ univ.image f, trim h (excessWeight m b (weight f w z)) := by
  let Y := univ.image f
  let F := fun z => univ.filter (fun x => f x = z)
  have row (z : V) (_ : z ∈ univ) :
      weight f w z ≤ (F z).card*(b-h) + (if z ∈ Y then h else 0) +
        (if z ∈ Y then trim h (excessWeight m b (weight f w z)) else 0) := by
    have v : weight f w z ≤ (F z).card*b := by
      have l := sum_le_sum (s := F z) fun x _ => up x
      rw [sum_const,nsmul_eq_mul] at l
      exact l
    by_cases hz : z ∈ Y
    · obtain ⟨x,hx,t⟩ := mem_image.mp hz
      have pos : 1 ≤ (F z).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,t⟩⟩
      simpa only [hz,↓reduceIte] using loss_row pos (top z) v lo eq hi
    have emp : F z = ∅ := eq_empty_of_forall_notMem fun x hx => hz
      (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    simp only [hz,↓reduceIte,add_zero,emp] at v ⊢
    simpa using v
  have card : (∑ z, ((F z).card:ℚ)) = (univ : Finset V).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise univ f (fun _ => (1:ℚ))
  have sum : (∑ z, weight f w z) = ∑ x, w x := sum_fiberwise univ f w
  have l := mul_le_mul_of_nonneg_left (sum_le_sum row) hr
  simp only [sum_add_distrib,sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    ← sum_mul,card,mul_add] at l
  unfold mass at sz ⊢
  unfold Y at l
  linarith only [l,congrArg (fun x => x*(b-h)) sz]

variable {I : Type*} [Fintype I] [Nonempty I]

theorem loss_discount (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p)
    (sz : mass r (univ : Finset V) = m)
    (lo : 0 ≤ h) (eq : h = 3*b-m) (hi : 2*b ≤ m)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, m*frequency A x ≤ b)
    (ind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → f x ≠ f y ∧ f y ∉ G (f x))
    (loopless : ∀ v, v ∉ G v)
    (rank : mass r (univ.image f) + q ≤ m) (degree : q ≤ p) :
    m*a ≤ m*b - h*(q-2/10^9) := by
  have pos : 0 ≤ m := sz ▸ mass_nonneg d.data.pos.le _
  let w := fun x => m*frequency A x
  have total : m*a ≤ r * ∑ x, w x := by
    unfold w
    rw [← mul_sum,mul_left_comm,integral_frequency]
    exact mul_le_mul_of_nonneg_left ((avg_const I _).symm.le.trans (avg_mono large)) pos
  have le := image_bounds pos ind loopless
  have row := loss_sum (f := f) d.data.pos.le sz lo eq hi w freq le.1
  let t := 2*mass r (univ.image f)-m+q
  have sum := clipped d deg lo (univ.image f) (fun z => excessWeight m b (weight f w z))
    (fun x y hy => excess_edge (le.2 _ _ hy))
    (by unfold t; linarith only [rank] : t ≤ mass r (univ.image f))
    (by rw [sz]; unfold t; linarith only [degree])
  unfold t at sum
  linarith only [row,total,sum]

end CernyManyInputs
