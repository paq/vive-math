module

public import Cerny.FifthArea

/-!
# Area Reduction in Terms of the Singleton-Fiber Fraction

Let s be the fraction of singleton fibers and a be the duration of the return map.
Using the same map before and after 1/4 reduces the area by at least
2659/10⁶ − ((22/25)s + 3a)/72. The switching point is chosen taking into account
outputs with preimages of size at least 4.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c r a u v w z s l k : ℚ}

def refund (k : ℚ) := 2659/10^6-k/72

/-- Here z is the sum of the rank and the count of outputs with preimage size at least 4,
and s is the number of singleton-fiber outputs divided by the core size. -/
def Joint (D : ℚ → ℚ → Prop) (c k : ℚ) : Prop :=
  Saving D c (1/6) (1/2-k) ∨ ∃ z s a, 0 ≤ s ∧ 0 ≤ a ∧
    22/25*s+3*a ≤ k ∧ 0 ≤ z ∧ z ≤ 2/3 ∧ z-s-a ≤ 1/2 ∧
    Saving D c (1/6) (z-s-a) ∧ Third D c z a ∧ Fifth D c (2*z-s) (z+2*a)

private theorem chord {l x u : ℚ} (pos : 0 ≤ l) (lo : l ≤ x) (hi : x ≤ u) :
    x^3 ≤ (l^2+l*u+u^2)*x-l*u*(l+u) := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
    (show 0 ≤ x+l+u by linarith only [pos,lo,hi])]

set_option maxHeartbeats 800000 in
theorem joint_gain (sp : 0 ≤ s) (ap : 0 ≤ a) (cost : 22/25*s+3*a ≤ k)
    (up : z-s-a ≤ 1/2) :
    ∃ w h t : ℚ, 0 ≤ w ∧ w ≤ 1/12 ∧ 2/5 ≤ h ∧ z+2*a ≤ h ∧
      2*z-s ≤ h+t ∧ 2/5 ≤ t ∧ t ≤ 1/2 ∧
      refund k ≤ earlierGain (z-s-a) z a w + fifthGain h t := by
  rcases le_total (z+2*a) (2/5:ℚ) with small|large
  · refine ⟨51/1000,2/5,2/5,by norm_num,by norm_num,le_rfl,small,
      by linarith only [sp,ap,small],le_rfl,by norm_num,?_⟩
    unfold refund earlierGain fifthGain
    linarith only [sp,ap,cost,small]
  let x := z-s-2*a-2/5
  have eq : x = z-s-2*a-2/5 := rfl
  have hi : x ≤ 1/10 := by linarith only [eq,up,ap]
  rcases le_total x (4/100:ℚ) with left|right
  · refine ⟨2888/10^5,z+2*a,44/100,by norm_num,by norm_num,large,le_rfl,
      by linarith only [left,eq],by norm_num,by norm_num,?_⟩
    unfold refund earlierGain fifthGain
    linarith only [sp,ap,cost,large]
  have fit (w : ℚ) (lo : 0 ≤ w) (le : w ≤ 1/12)
      (short : refund k ≤ earlierGain (z-s-a) z a w + fifthGain (z+2*a) (x+2/5)) :
      ∃ w h t : ℚ, 0 ≤ w ∧ w ≤ 1/12 ∧ 2/5 ≤ h ∧ z+2*a ≤ h ∧
        2*z-s ≤ h+t ∧ 2/5 ≤ t ∧ t ≤ 1/2 ∧
        refund k ≤ earlierGain (z-s-a) z a w + fifthGain h t :=
    ⟨w,z+2*a,x+2/5,lo,le,large,le_rfl,by linarith only [eq],by linarith only [right],
      by linarith only [hi],short⟩
  rcases le_total x (55/1000:ℚ) with cut|more
  · apply fit (25/1000) (by norm_num) (by norm_num)
    unfold refund earlierGain fifthGain
    rw [add_sub_cancel_right]
    linarith only [chord (by norm_num) right cut,sp,ap,cost,eq,right,cut]
  rcases le_total x (65/1000:ℚ) with cut|next
  · apply fit (20/1000) (by norm_num) (by norm_num)
    unfold refund earlierGain fifthGain
    rw [add_sub_cancel_right]
    linarith only [chord (by norm_num) more cut,sp,ap,cost,eq,more,cut]
  rcases le_total x (8/100:ℚ) with cut|last
  · apply fit (15/1000) (by norm_num) (by norm_num)
    unfold refund earlierGain fifthGain
    rw [add_sub_cancel_right]
    linarith only [chord (by norm_num) next cut,sp,ap,cost,eq,next,cut]
  apply fit (5/1000) (by norm_num) (by norm_num)
  unfold refund earlierGain fifthGain
  rw [add_sub_cancel_right]
  linarith only [chord (by norm_num) last hi,sp,ap,cost,eq,last,hi]

theorem Model.joint_area (f : Model D e c) (sav : Joint D c k) (pos : 0 ≤ k) :
    Area D e c r (1/6) (1/2) (1/18-refund k+1/10^8) := by
  rcases sav with left|⟨z,s,a,sp,ap,cost,zp,top,up,first,second,third⟩
  · have arc := f.arc (r := r) left (by linarith) (by norm_num)
    have stop := f.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/4) le_rfl (by norm_num)
    refine (arc.add stop (by norm_num) (by norm_num)).le f.lt.le ?_
    unfold refund primitive
    linarith only
  obtain ⟨w,h,t,lo,hi,base,low,high,tl,tu,bound⟩ := joint_gain sp ap cost up
  have p := f.earlier_area (r := r) first second up zp top ap lo hi
  have q := f.fifth_area (r := r) third base low high tl tu
  refine (p.add q (by norm_num) (by norm_num)).le f.lt.le ?_
  linarith only [bound]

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

theorem Scene.joint (f : Scene M ι π v J) (small : C ≤ 1/2) {A : X → X} {k : ℚ}
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ 1/6)
    (few : 22/25*(mass e (Finset.univ.image A)-mass e (many A)) ≤ (1-C)*(k-3*a)) :
    Joint (Due M ι J) C k := by
  have hp := sub_pos.mpr f.lt
  let z := (mass e (Finset.univ.image A)+mass e (four A))/(1-C)
  let s := (mass e (Finset.univ.image A)-mass e (many A))/(1-C)
  have ze : mass e (Finset.univ.image A)+mass e (four A) = (1-C)*z :=
    (mul_div_cancel₀ _ hp.ne').symm
  have se : mass e (Finset.univ.image A)-mass e (many A) = (1-C)*s :=
    (mul_div_cancel₀ _ hp.ne').symm
  have zp : 0 ≤ z := div_nonneg
    (add_nonneg (mass_nonneg (by positivity) _) (mass_nonneg (by positivity) _)) hp.le
  have sp : 0 ≤ s := div_nonneg
    (sub_nonneg.mpr (mass_mono (by positivity) sdiff_subset)) hp.le
  have stop : s ≤ 1 := by
    apply (div_le_one hp).mpr
    linarith only [mass_nonneg (by positivity : 0 ≤ e) (many A),
      mass_mono (by positivity : 0 ≤ e) (subset_univ (Finset.univ.image A)),f.univ]
  have cost : 22/25*s+3*a ≤ k := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [se,few]
  rcases le_total (1/2-k) (z-s-a) with large|short
  · left
    exact f.saving_plus small real dur non le (by linarith only [cost,sp,non])
      (by linarith only [se,ze,mul_le_mul_of_nonneg_left large hp.le])
  have high : z ≤ 2/3 := by linarith only [short,cost,stop,non]
  have cap : z-s-a ≤ 1/2 := by linarith only [short,cost,sp,non]
  refine Or.inr ⟨z,s,a,sp,non,cost,zp,high,cap,?_,f.third small real dur non le ze,?_⟩
  · exact f.saving_plus small real dur non le cap (by linarith only [ze,se])
  exact f.fifth small real dur non (by linarith only [le])
    (by linarith only [ze,se,mass_nonneg (by positivity : 0 ≤ e) (four A)])
    (by linarith only [ze])

end CernyWindows
