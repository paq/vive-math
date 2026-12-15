module

public import Cerny.PairRange
public import Cerny.PairBands

/-!
# Simultaneous Constraints in a Single Automaton

Let a be the independent-set fraction at height y and z the residual neighborhood fraction
after merging. If overlap persists across k steps then 2y+2kz ≤ 1 up to error,
while summing weights across all layers yields the additional constraint za ≤ (1−3a)(1−2a).
-/

@[expose] public section

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s u d J L n m R T ℓ j i : ℕ} {x y c a b : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))

open CernySurvival CernyCutAverage
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

open CernyManyInputs

open CernyPairCover

local notation "normFactor" => ((10:ℚ)^12/(1-C))
local notation "bigMass" => (((10:ℚ)^12/(1-C))*(1/(Fintype.card Q:ℚ)))
local notation "returning" => (CernyReturn.machine M ι π)
variable {t z : ℚ}


theorem Scene.pair_tests (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (due : Due M ι J x t) (late : y ≤ height C t) (yp : 1/100000 ≤ y)
    (pay : delay C ≤ y) (zd : 2/100000 ≤ z) (zu : z ≤ 2/5)
    (remain : 1-(Rstar)+z ≤ 2*(y-delay C))
    (low : (1-C)*(a+1/10^9) ≤ 1-x) (cap : a ≤ 1/3) :
    (∀ i : ℕ, 1/10^8+(i+1:ℚ)*(1-3*a+1/10^8) < a →
      2*y+(i+1:ℚ)*(2*z-41/10^6) ≤ 1) ∧
    (1/4 ≤ a → 4/100000 ≤ z → z ≤ 2*y →
      (z-21/10^6)*a ≤ (1-3*a)*(1-2*a)+1/10^7) := by
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  have hp := sub_pos.mpr f.lt
  have hy := mul_nonneg hp.le (show 0 ≤ y by linarith only [yp])
  have pay' : ((1:ℕ):ℚ)*delay C ≤ y := by simpa
  obtain ⟨s,t₀,u,d,cal,deg,time⟩ := f.now hs ind pay' late
  obtain ⟨s',t',u',d',old,prev,short⟩ := f.then_window hs ind pay' late
  obtain ⟨n,hn,U,B,p⟩ := f.pattern cal (by
    norm_num [CernyOnset.lower,precision]; linarith only [deg,hy]) S ind
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simp only [one_mul,Nat.cast_one] at time prev short
  have ready := f.begin_pair cal hs ind time p
  have close : L ≤ s+W := cal.close
  let w := π M.start
  obtain ⟨data,_,_,_⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core cal
  obtain ⟨early,_,_,_⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core old
  have ec : (1-C)*(1-(Rstar)+z)+3/10^8 ≤ mass e (graph M ι s' w) := by
    linarith only [early.degree w,prev,mul_le_mul_of_nonneg_left remain hp.le]
  obtain ⟨b,c,Z,many,bc,adj⟩ := f.common dur small p ready (by omega) w ec
  have start : (1-C)*(2*y)+1/10^9 ≤ mass e (graph M ι s w \ B w) := by
    have fb := (mass_mono data.pos.le (inter_subset_right (s₁ := graph M ι s w))).trans
      (few_bad p w)
    linarith only [mass_diff e (graph M ι s w) (B w),fb,data.degree w,deg]
  have enough := f.scale_lower _ start
  have diag (q : X) : a ≤ overlap U q q := by
    have a₁ := p.diag q
    rw [f.univ,f.mass_eq] at a₁
    unfold error at a₁
    apply le_of_mul_le_mul_left _ hp
    linarith only [a₁,low,small]
  have first : 2*y*10^12 ≤ mass bigMass (graph M ι s w \ B w) := by linarith only [enough]
  have flow := f.return_flow small cal
  constructor
  · have clique (v : X) (hv : v ∈ Z) : Z ⊆ partners U (1/10^11) v := by
      intro q hq
      exact mem_partners.mpr ⟨b,c,bc,(adj v hv).1,(adj v hv).2,(adj q hq).1,(adj q hq).2⟩
    exact p.ladder flow (by norm_num [error]) le_rfl le_rfl diag cap first
      (by linarith only [yp]) Z many clique zd zu
  intro big enough_z fit
  exact band_cost big cap enough_z zu
    (p.bands flow (by norm_num [error]) le_rfl le_rfl diag cap big first fit
      b c bc Z many adj enough_z zu)

theorem Scene.ladder (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (due : Due M ι J x t) (late : y ≤ height C t) (yp : 1/100000 ≤ y)
    (pay : delay C ≤ y) (zd : 2/100000 ≤ z) (zu : z ≤ 2/5)
    (remain : 1-(Rstar)+z ≤ 2*(y-delay C))
    (low : (1-C)*(a+1/10^9) ≤ 1-x) (cap : a ≤ 1/3)
    (i : ℕ) (room : 1/10^8+(i+1:ℚ)*(1-3*a+1/10^8) < a) :
    2*y+(i+1:ℚ)*(2*z-41/10^6) ≤ 1 :=
  (f.pair_tests dur small due late yp pay zd zu remain low cap).1 i room

end CernyWindows

namespace CernyBudget

variable {a p z b : ℚ}

theorem ladder_cost (cap : a ≤ 1/3) (lt : p ≤ 1) (pos : 0 < z)
    (ladder : ∀ i : ℕ, 1/10^8+(i+1:ℚ)*(1-3*a+1/10^8) < a → p+(i+1:ℚ)*z ≤ 1) :
    z*(a-1/10^8) ≤ (1-p+z)*(1-3*a+1/10^8) := by
  let i := ⌊(1-p)/z⌋₊
  have low : (i:ℚ)*z ≤ 1-p := (le_div_iff₀ pos).mp (Nat.floor_le (by
    exact div_nonneg (sub_nonneg.mpr lt) pos.le))
  have high : 1-p < (i+1:ℚ)*z := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have bound : a ≤ 1/10^8+(i+1:ℚ)*(1-3*a+1/10^8) := by
    by_contra! big
    linarith only [high,ladder i big]
  have σ : 0 ≤ 1-3*a+1/10^8 := by linarith only [cap]
  linarith only [mul_le_mul_of_nonneg_left bound pos.le,mul_le_mul_of_nonneg_right low σ]

end CernyBudget
