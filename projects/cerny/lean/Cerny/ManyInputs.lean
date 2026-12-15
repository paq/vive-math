module

public import Cerny.ThresholdSum
public import Cerny.Survival

/-!
# Outputs with Multiple Preimages and Independent Sets

Weight vertices by membership frequency across short-word shifts of an independent set.
With input weight cap b, size-2 fibers contribute at most 2b, while fibers of size ≥ 4
contribute at most the total mass; this gap is tracked simultaneously.
-/

@[expose] public section

namespace CernyManyInputs

open Finset CernyExpansion CernyLinkExtrema CernyCutAverage CernyCoverage CernyOscillation
open CernyFibreWeight CernyThresholdSum CernySurvival
open scoped Classical

variable {V α : Type*} [Fintype V] [DecidableEq V] {M : DFA α V}
variable {G : V → Finset V} {J K : ℕ} {p e r a b h m : ℚ} {f : V → V}

def many (f : V → V) := univ.image f \ few f 1

theorem inputs (f : V → V) :
    ∃ P : Finset V, (many f).card + P.card = (univ.image f).card ∧
      ∀ B : Finset V, (B.image f).card + (P \ B).card ≤ (univ.image f).card := by
  obtain ⟨P,lo,up,_,hit⟩ := small_inputs f 1
  have eq : (few f 1).card = P.card := by omega
  refine ⟨P,?_,?_⟩
  · rw [← eq]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  intro B
  have a := hit B
  have z := card_sdiff_add_card_inter P B
  omega

theorem two {z : V} (hz : z ∈ many f) :
    2 ≤ (univ.filter (fun x => f x = z)).card := by
  obtain ⟨hit,no⟩ := mem_sdiff.mp hz
  exact Nat.lt_of_not_le fun h => no (mem_filter.mpr ⟨hit,h⟩)

def four (f : V → V) := univ.image f \ few f 3

theorem four_size {z : V} (hz : z ∈ four f) :
    4 ≤ (univ.filter (fun x => f x = z)).card := by
  obtain ⟨hit,no⟩ := mem_sdiff.mp hz
  exact Nat.lt_of_not_le fun h => no (mem_filter.mpr ⟨hit,h⟩)

theorem four_sub (f : V → V) : four f ⊆ many f := by
  intro z hz
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h =>
    (by have := four_size hz; have := (mem_filter.mp h).2; omega)⟩

private theorem row {n : ℕ} {z : ℚ} (hh : 0 ≤ h) (eq : h = 2*b-m/2) (limit : 2*b ≤ m)
    (mp : 0 ≤ m) (w : z ≤ n*b) (cap : z ≤ m) (size : 2 ≤ n) :
    z+h+(if 4 ≤ n then 2*h else 0) ≤ n*b+trim h (z-m/2) := by
  have l := trim_ge hh (z-m/2)
  have bp : 0 ≤ b := by linarith only [hh,eq,mp]
  rw [min_def] at l
  split
  next high =>
    have ge : (4:ℚ) ≤ n := by exact_mod_cast high
    split at l <;> linarith only [l,cap,eq,mul_le_mul_of_nonneg_right ge bp,hh,limit]
  have ge : (2:ℚ) ≤ n := by exact_mod_cast size
  split at l <;> linarith only [l,w,eq,mul_le_mul_of_nonneg_right ge bp]

theorem fibre_sum (hr : 0 ≤ r) (sz : mass r (univ : Finset V) = m)
    (hh : 0 ≤ h) (eq : h = 2*b-m/2) (limit : 2*b ≤ m)
    (w : V → ℚ) (up : ∀ x, w x ≤ b) (top : ∀ z, weight f w z ≤ m) :
    r * (∑ x, w x) + mass r (many f)*h + mass r (four f)*(2*h) ≤
      m*b + r * ∑ z ∈ many f, trim h (weight f w z-m/2) := by
  let B := many f
  let U := four f
  let Z := fun z => weight f w z-m/2
  let F := fun z => univ.filter (fun x => f x = z)
  have mp : 0 ≤ m := sz ▸ mass_nonneg hr _
  have at_z (z : V) (_ : z ∈ univ) :
      weight f w z + (if z ∈ B then h else 0) + (if z ∈ U then 2*h else 0) ≤
        (F z).card*b + (if z ∈ B then trim h (Z z) else 0) := by
    have v : weight f w z ≤ (F z).card*b := by
      have l := sum_le_sum (s := F z) fun x _ => up x
      rw [sum_const,nsmul_eq_mul] at l
      exact l
    by_cases hz : z ∈ B
    · have eqU : z ∈ U ↔ 4 ≤ (F z).card :=
        ⟨four_size,fun hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun he =>
          (by have l : (F z).card ≤ 3 := (mem_filter.mp he).2; omega)⟩⟩
      simp only [hz,eqU,↓reduceIte]
      exact row hh eq limit mp v (top z) (two hz)
    have no : z ∉ U := fun h => hz (four_sub f h)
    simpa only [hz,no,↓reduceIte,add_zero] using v
  have card : (∑ z, ((F z).card:ℚ)) = (univ : Finset V).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise univ f (fun _ => (1:ℚ))
  have sum : (∑ z, weight f w z) = ∑ x, w x := sum_fiberwise univ f w
  have l := mul_le_mul_of_nonneg_left (sum_le_sum at_z) hr
  simp only [sum_add_distrib,sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    ← sum_mul,card,mul_add] at l
  unfold mass at sz ⊢
  unfold Z B U at l
  linarith only [l,congrArg (fun x => x*b) sz]

variable {I : Type*} [Fintype I] [Nonempty I] {q : ℚ}

theorem discount (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p)
    (sz : mass r (univ : Finset V) = m)
    (hh : 0 ≤ h) (eq : h = 2*b-m/2) (limit : 2*b ≤ m)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, m*frequency A x ≤ b)
    (ind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → f x ≠ f y ∧ f y ∉ G (f x))
    (loopless : ∀ v, v ∉ G v)
    (small : q ≤ mass r (many f)) (cap : q ≤ 2*mass r (many f)-m+p) :
    m*a ≤ m*b - h*(q+2*mass r (four f)-2/10^9) := by
  have pos : 0 ≤ m := sz ▸ mass_nonneg d.data.pos.le _
  let w := fun x => m*frequency A x
  have total : m*a ≤ r * ∑ x, w x := by
    unfold w
    rw [← mul_sum,mul_left_comm,integral_frequency]
    exact mul_le_mul_of_nonneg_left ((avg_const I _).symm.le.trans (avg_mono large)) pos
  have row := fibre_sum (f := f) d.data.pos.le sz hh eq limit w freq (image_bounds pos ind loopless).1
  have le := (image_bounds pos ind loopless).2
  have lower (x y : V) (hy : y ∈ G x) :
      (weight f w x-m/2)+(weight f w y-m/2) ≤ 0 := by
    have l : weight f w x+weight f w y ≤ m := le _ _ hy
    linarith only [l]
  have sum := clipped d deg hh (many f) (fun z => weight f w z-m/2)
    lower small (by rw [sz]; exact cap)
  linarith only [row,sum,total]

end CernyManyInputs
