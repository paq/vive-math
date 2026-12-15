module

public import Cerny.Forced
public import Cerny.TripleClip

/-!
# Multi-Preimage Outputs Reduce Later Cost

Let D be the duration of the return map to the core. If the fraction of outputs with
at least two preimages minus D is at least K, then at time y ≥ D the independent-set
fraction is bounded by (1−K)(1−4y)+4y² up to an error term.
-/

@[expose] public section

namespace CernyBudget

def parabola (k y : ℚ) := (1-k)*(1-4*y)+4*y^2+1/10^8

def Saving (D : ℚ → ℚ → Prop) (c l k : ℚ) : Prop :=
  ∀ x t, D x t → ∀ y, l ≤ y → y ≤ 1/4 → y ≤ height c t → 1-x ≤ (1-c)*parabola k y

def tripleArc (z a y : ℚ) :=
  (1-3*(1/2-y))*z + (3*(1/2-y)-1/2)*(1-2*(y-a)) + 1/10^8

def Third (D : ℚ → ℚ → Prop) (c z a : ℚ) : Prop :=
  ∀ x t, D x t → ∀ y, 1/6 ≤ y → y ≤ 57/200 → z+2*y ≤ 1 → y ≤ height c t → 1-x ≤ (1-c)*tripleArc z a y

/-- Here z is the image fraction plus the fraction of outputs with at least 4 preimages.
The same z is used in both estimates derived from a single map. -/
def Narrow (D : ℚ → ℚ → Prop) (c k : ℚ) : Prop :=
  Saving D c (1/6) (49/100-k) ∨ ∃ z a, 0 ≤ a ∧ 3*a ≤ k ∧ 0 ≤ z ∧ z ≤ 49/100 ∧
    Saving D c (1/6) (z+2*a-k) ∧ Third D c z a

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

open CernySurvival CernyCutAverage
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

open CernyManyInputs

variable {k l : ℚ} {A : X → X}

theorem Scene.before_return (f : Scene M ι π v J)
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (ay : a ≤ y) {q : ℚ} (due : Due M ι J x q) (late : y ≤ height C q) :
    ∃ (s d : ℕ) (δ : ℚ) (m : ℕ) (B : Fin m → Finset X),
      0 < m ∧ Tests (machine M ι π) (graph M ι s) e ((d:ℚ)/N) δ J (resolution J) ∧
      1/10^9 ≤ (d:ℚ)/N ∧ 2*(1-C)*(y-a) ≤ (d:ℚ)/N ∧
      (∀ i, 1-x-(1-C)/10^9 ≤ mass e (B i)) ∧
      (∀ z, (1-C)*CernyCoverage.frequency B z ≤ (1-C)*(1/2-y)) ∧
      (∀ i, ∀ z ∈ B i, ∀ w ∈ B i, z ≠ w → A z ≠ A w ∧ A w ∉ graph M ι s (A z)) := by
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  have hp := sub_pos.mpr f.lt
  have hy := non.trans ay
  obtain ⟨s,t,u,d,cal,deg⟩ := f.stage hs ind hy (by
    have b := (le_div_iff₀ f.model.tail_pos).mp late
    unfold head at b
    linarith only [b,show 0 ≤ 21/(J:ℚ) by positivity])
  obtain ⟨s',t',u',d',earlier,old,time⟩ := f.past hs ind dur ay late
  obtain ⟨δ,dat⟩ := f.tests earlier
  have gap : ℓ+s' ≤ s := by have close : L ≤ s+W := cal.close; omega
  have prod := mul_nonneg hp.le hy
  have low : 1/10^9 ≤ (d':ℚ)/N := by
    linarith only [old,mul_nonneg hp.le (sub_nonneg.mpr ay)]
  obtain ⟨m,hm,B,apart,big,freq⟩ := CernyTrim.family f.ready f.large f.stable f.core
    f.sc f.reset cal S ind (by linarith only [deg,prod])
  have separate (i : Fin m) (z : X) (hz : z ∈ B i) (w : X) (hw : w ∈ B i)
      (ne : z ≠ w) : A z ≠ A w ∧ A w ∉ graph M ι s' (A z) := by
    have no (u : Merges M s' (ι (A z)) (ι (A w))) := apart _ _ hz _ hw ne (real.pull u gap)
    exact ⟨fun eq => no (by rw [eq]; exact Merges.refl _ _ _),
      fun mem => no (mem_graph.mp mem).2⟩
  refine ⟨s',d',δ,m,B,hm,dat,low,by linarith only [old],?_,?_,separate⟩
  · simpa only [f.mass_eq S,f.univ] using big
  intro z
  have b := freq z
  rw [f.univ] at b
  linarith only [b,deg]

theorem Scene.saving_plus (f : Scene M ι π v J) (small : C ≤ 1/2)
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ l) (upper : k ≤ 1/2)
    (large : (1-C)*(k+a) ≤ mass e (many A) + mass e (four A)) :
    Saving (Due M ι J) C l k := by
  intro x q due y yl high late
  have hp := sub_pos.mpr f.lt
  have prod := mul_nonneg hp.le (non.trans (le.trans yl))
  obtain ⟨s',d',δ,m,B,hm,dat,low,old,big,freq,separate⟩ :=
    f.before_return real dur non (le.trans yl) due late
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let h := (1-C)*(1/2-2*y)
  have pos : 0 ≤ h := mul_nonneg hp.le (by linarith only [high])
  let q := (1-C)*(2*k-1+2*y)-2*mass e (four A)
  have row : q ≤ mass e (many A) := by
    unfold q
    have cmp := mul_le_mul_of_nonneg_left
      (show 2*k-1+2*y ≤ k+a by linarith only [high,non,upper]) hp.le
    linarith only [cmp,large,mass_nonneg dat.data.pos.le (four A)]
  have rate : q ≤ 2*mass e (many A)-(1-C)+(d':ℚ)/N := by
    unfold q
    linarith only [old,large]
  have cut := discount dat low f.univ pos (b := (1-C)*(1/2-y)) (by unfold h; ring)
    (by linarith only [prod]) B big freq separate (fun z edge => (mem_graph.mp edge).1 rfl) row rate
  apply le_of_mul_le_mul_left _ hp
  unfold h q at cut
  unfold parabola
  linarith only [cut,mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-C by linarith) hp.le,prod,hp]

theorem Scene.saving (f : Scene M ι π v J) (small : C ≤ 1/2)
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ l) (upper : k ≤ 1/2)
    (large : (1-C)*(k+a) ≤ mass e (many A)) :
    Saving (Due M ι J) C l k := by
  exact f.saving_plus small real dur non le upper
    (large.trans (le_add_of_nonneg_right (mass_nonneg (by positivity) (four A))))

theorem Scene.third (f : Scene M ι π v J) (small : C ≤ 1/2) {z : ℚ}
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ 1/6)
    (eq : mass e (Finset.univ.image A) + mass e (four A) = (1-C)*z) :
    Third (Due M ι J) C z a := by
  intro x t due y yl high paid late
  have hp := sub_pos.mpr f.lt
  obtain ⟨s',d',δ,m,B,hm,dat,low,old,big,freq,separate⟩ :=
    f.before_return real dur non (le.trans yl) due late
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let h := (1-C)*(3*(1/2-y)-1/2)
  have pos : 0 ≤ h := mul_nonneg hp.le (by linarith only [high])
  have rank : mass e (Finset.univ.image A) + 2*(1-C)*(y-a) ≤ 1-C := by
    linarith only [eq,mass_nonneg dat.data.pos.le (four A),mul_le_mul_of_nonneg_left
      (show z+2*(y-a) ≤ 1 by linarith only [paid,non]) hp.le]
  have hb : 3*((1-C)*(1/2-y)) ≤ 1-C := by linarith only [mul_le_mul_of_nonneg_left yl hp.le]
  have cut := triple_discount dat low f.univ hb (by unfold h; ring) pos
    B big freq separate (fun z edge => (mem_graph.mp edge).1 rfl) rank old
  rw [eq] at cut
  have cap : h ≤ (1-C)/2 := by unfold h; linarith only [hb]
  apply le_of_mul_le_mul_left _ hp
  unfold h at cut cap
  unfold tripleArc
  linarith only [cut,cap,hp,mul_le_mul_of_nonneg_left
    (show 1/2 ≤ 1-C by linarith only [small]) hp.le]

theorem Scene.narrow (f : Scene M ι π v J) (small : C ≤ 1/2)
    (real : Realizes M ι ℓ A) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (non : 0 ≤ a) (le : a ≤ 1/6)
    (few : mass e (Finset.univ.image A) - mass e (many A) ≤ (1-C)*(k-3*a)) :
    Narrow (Due M ι J) C k := by
  have hp := sub_pos.mpr f.lt
  let z := (mass e (Finset.univ.image A) + mass e (four A))/(1-C)
  have eq : mass e (Finset.univ.image A) + mass e (four A) = (1-C)*z :=
    (mul_div_cancel₀ _ hp.ne').symm
  have S : mass e (many A) ≤ mass e (Finset.univ.image A) :=
    mass_mono (by positivity) sdiff_subset
  have t : 3*a ≤ k :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr S).trans few) hp)
  have zp : 0 ≤ z := div_nonneg
    (add_nonneg (mass_nonneg (by positivity) _) (mass_nonneg (by positivity) _)) hp.le
  rcases le_total z (49/100) with lo|hi
  · refine Or.inr ⟨z,a,non,t,zp,lo,?_,f.third small real dur non le eq⟩
    exact f.saving_plus small real dur non le (by linarith only [lo,t,non])
      (by linarith only [eq,few])
  left
  exact f.saving_plus small real dur non le (by linarith only [t,non])
    (by linarith only [eq,few,mul_le_mul_of_nonneg_left hi hp.le,mul_nonneg hp.le non])

end CernyWindows
