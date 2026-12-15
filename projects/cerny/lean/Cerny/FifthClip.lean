module

public import Cerny.LossClip
public import Cerny.TailRule

/-!
# Weight deficit past time 1/4

When the upper bound b on input weight lies between m/5 and m/4, a 2-state
preimage carries weight at most 2b. We use the gap 5b−m between its complement
m−2b and the 3-state upper bound 3b, retaining a correction for preimages of
size at least 4.
-/

@[expose] public section

namespace CernyManyInputs

open Finset CernyExpansion CernyLinkExtrema CernyCutAverage CernyCoverage CernyOscillation
open CernyFibreWeight CernyThresholdSum CernySurvival
open scoped Classical

variable {V α : Type*} [Fintype V] [DecidableEq V] {M : DFA α V}
variable {G : V → Finset V} {J K : ℕ} {p e r a b h m : ℚ} {f : V → V}

private theorem fifth_row {n : ℕ} {z : ℚ} (hh : 0 ≤ h) (eq : h = 5*b-m) (limit : 4*b ≤ m)
    (w : z ≤ n*b) (cap : z ≤ m) (size : 2 ≤ n) :
    z ≤ n*(b-h) + 2*h + (if 4 ≤ n then h else 0) + trim h (excessWeight m (2*b) z) := by
  have bp : 0 ≤ b-h := by linarith
  have ex := trim_ge hh (excessWeight m (2*b) z)
  rcases size.eq_or_lt with rfl|gt
  · norm_num at w ⊢
    have low : z-2*b ≤ excessWeight m (2*b) z := by
      unfold excessWeight
      rw [max_eq_right (show 0 ≤ 2*b-z by linarith)]
      linarith only [le_max_left 0 (z-(m-2*b))]
    linarith only [le_trans (le_min (show z-2*b ≤ h by linarith) low) ex]
  have low : z-(m-2*b) ≤ excessWeight m (2*b) z := by
    unfold excessWeight
    rw [max_def 0 (2*b-z)]
    split
    · linarith only [le_max_left 0 (z-(m-2*b)),limit]
    linarith only [le_max_right 0 (z-(m-2*b))]
  rw [min_def] at ex
  split
  next hi =>
    have ge : (4:ℚ) ≤ n := by exact_mod_cast hi
    rcases hi.eq_or_lt with rfl|more
    · norm_num at *
      split at ex <;> linarith
    have high : (5:ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    split at ex <;> linarith only [ex,low,eq,cap,hh,bp,mul_le_mul_of_nonneg_right high bp]
  next sm =>
    have n3 : n = 3 := by omega
    subst n
    norm_num at w ⊢
    split at ex <;> linarith

theorem fifth_sum (hr : 0 ≤ r) (sz : mass r (univ : Finset V) = m)
    (hh : 0 ≤ h) (eq : h = 5*b-m) (limit : 4*b ≤ m)
    (w : V → ℚ) (up : ∀ x, w x ≤ b) (top : ∀ z, weight f w z ≤ m) :
    r * (∑ x, w x) ≤ m*(b-h) + (mass r (univ.image f)+mass r (many f)+mass r (four f))*h +
      r * ∑ z ∈ many f, trim h (excessWeight m (2*b) (weight f w z)) := by
  let B := many f
  let Y := univ.image f
  let U := four f
  let Z := fun z => excessWeight m (2*b) (weight f w z)
  let F := fun z => univ.filter (fun x => f x = z)
  have at_z (z : V) (_ : z ∈ univ) :
      weight f w z ≤ (F z).card*(b-h) + (if z ∈ Y then h else 0) +
        (if z ∈ B then h else 0) + (if z ∈ U then h else 0) +
        (if z ∈ B then trim h (Z z) else 0) := by
    have v : weight f w z ≤ (F z).card*b := by
      have l := sum_le_sum (s := F z) fun x _ => up x
      rw [sum_const,nsmul_eq_mul] at l
      exact l
    by_cases hz : z ∈ B
    · have eqU : z ∈ U ↔ 4 ≤ (F z).card :=
        ⟨four_size,fun hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun he =>
          (by have l : (F z).card ≤ 3 := (mem_filter.mp he).2; omega)⟩⟩
      have hit : z ∈ Y := (mem_sdiff.mp hz).1
      simp only [hz,eqU,hit,↓reduceIte,Z]
      linarith only [fifth_row hh eq limit v (top z) (two hz)]
    have no : z ∉ U := fun h => hz (four_sub f h)
    simp only [hz,no,↓reduceIte,add_zero]
    split
    next hit =>
      have sm : z ∈ few f 1 := of_not_not fun bad => hz (mem_sdiff.mpr ⟨hit,bad⟩)
      have up : ((F z).card:ℚ) ≤ 1 := by exact_mod_cast (mem_filter.mp sm).2
      linarith only [v,mul_le_mul_of_nonneg_right up hh]
    next miss =>
      have emp : F z = ∅ := eq_empty_of_forall_notMem fun x hx =>
        miss (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      simp [emp] at v ⊢
      exact v
  have card : (∑ z, ((F z).card:ℚ)) = (univ : Finset V).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise univ f (fun _ => (1:ℚ))
  have sum : (∑ z, weight f w z) = ∑ x, w x := sum_fiberwise univ f w
  have l := mul_le_mul_of_nonneg_left (sum_le_sum at_z) hr
  simp only [sum_add_distrib,sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    ← sum_mul,card,mul_add] at l
  unfold mass at sz ⊢
  unfold Z B U Y at l
  linarith only [l,congrArg (fun x => x*(b-h)) sz]

variable {I : Type*} [Fintype I] [Nonempty I] {q : ℚ}

theorem fifth_discount (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p)
    (sz : mass r (univ : Finset V) = m)
    (hh : 0 ≤ h) (eq : h = 5*b-m) (limit : 4*b ≤ m)
    (A : I → Finset V) (large : ∀ i, a ≤ mass r (A i)) (freq : ∀ x, m*frequency A x ≤ b)
    (ind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → f x ≠ f y ∧ f y ∉ G (f x))
    (loopless : ∀ v, v ∉ G v)
    (small : q+mass r (univ.image f)+mass r (four f)+mass r (many f) ≤ m)
    (cap : q+mass r (univ.image f)+mass r (four f) ≤ p) :
    m*a ≤ m*b - h*(q-2/10^9) := by
  have pos : 0 ≤ m := sz ▸ mass_nonneg d.data.pos.le _
  let w := fun x => m*frequency A x
  have total : m*a ≤ r * ∑ x, w x := by
    unfold w
    rw [← mul_sum,mul_left_comm,integral_frequency]
    exact mul_le_mul_of_nonneg_left ((avg_const I _).symm.le.trans (avg_mono large)) pos
  have le := image_bounds pos ind loopless
  have row := fifth_sum (f := f) d.data.pos.le sz hh eq limit w freq le.1
  let t := q+mass r (univ.image f)+mass r (four f)+2*mass r (many f)-m
  have sum := clipped d deg hh (many f) (fun z => excessWeight m (2*b) (weight f w z))
    (fun x y hy => excess_edge (le.2 _ _ hy))
    (by unfold t; linarith only [small] : t ≤ mass r (many f))
    (by rw [sz]; unfold t; linarith only [cap])
  unfold t at sum
  linarith only [row,total,sum]

end CernyManyInputs

namespace CernyBudget

def fifthLine (q y : ℚ) := 1/2-y - (3/2-5*y)*q + 1/10^8

/-- v bounds the sum of the rank and the fraction of outputs with preimage size
at least 4, plus twice the time; u bounds the same sum plus the fraction of
outputs with preimage size at least 2. -/
def Fifth (D : ℚ → ℚ → Prop) (c u v : ℚ) : Prop :=
  ∀ x t, D x t → ∀ y, 1/4 ≤ y → y ≤ 3/10 → y ≤ height c t →
    ∀ q, q ≤ 1-u → q ≤ 2*y-v → 1-x ≤ (1-c)*fifthLine q y

end CernyBudget

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s t u d J L n m R T ℓ j i : ℕ} {x y c a b : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))


open CernyManyInputs

theorem Scene.fifth (f : Scene M ι π v J) (small : C ≤ 1/2)
    {A : X → X} {r z : ℚ} (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ 1/4)
    (low : mass e (Finset.univ.image A)+mass e (four A)+mass e (many A) ≤ (1-C)*r)
    (high : mass e (Finset.univ.image A)+mass e (four A) ≤ (1-C)*(z-2*a)) :
    Fifth (Due M ι J) C r z := by
  intro x t due y yl top late q qr qz
  have hp := sub_pos.mpr f.lt
  obtain ⟨s',d',δ,m,B,hm,dat,deg,old,big,freq,separate⟩ :=
    f.before_return real dur non (le.trans yl) due late
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let h := (1-C)*(3/2-5*y)
  have pos : 0 ≤ h := mul_nonneg hp.le (by linarith only [top])
  have lim : h ≤ (1-C)/4 := by
    unfold h
    linarith only [mul_le_mul_of_nonneg_left yl hp.le]
  have bound : 4*((1-C)*(1/2-y)) ≤ 1-C := by
    linarith only [mul_le_mul_of_nonneg_left yl hp.le]
  have cut := fifth_discount (f := A) (q := (1-C)*q) dat deg f.univ pos
    (by unfold h; ring : h = 5*((1-C)*(1/2-y))-(1-C)) bound B big freq separate
    (fun z edge => (mem_graph.mp edge).1 rfl)
    (by linarith only [low,mul_le_mul_of_nonneg_left qr hp.le])
    (by linarith only [old,high,mul_le_mul_of_nonneg_left qz hp.le])
  apply le_of_mul_le_mul_left _ hp
  unfold h at cut lim
  unfold fifthLine
  linarith only [cut,lim,hp,mul_le_mul_of_nonneg_left
    (show 1/2 ≤ 1-C by linarith only [small]) hp.le]

end CernyWindows
