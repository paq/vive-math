module

public import Cerny.PairCap

/-!
# Quadratic Upper Bound on Independent-Set Fraction

Let b be the height where common neighborhoods start persisting. Increasing height by x
gives neighborhood fraction at least 2x; writing a = 1/3−s turns 2xa ≤ (1−3a)(1−2a)
into 2x/3 ≤ s(1+2x+6s), yielding a linear lower bound on s/x and polynomial integration.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

def pivot (c g : ℚ) := base c + (1-g)/2 + 21/10^6

def curve (x : ℚ) := 1/3-23*x/36+9*x^2/4

def WeightCurve (D : ℚ → ℚ → Prop) (c b : ℚ) : Prop :=
  ∀ x t, D x t → ∀ y, b < y → y ≤ b+7/120 → y ≤ 1/4 → y ≤ height c t →
    1-x ≤ (1-c)*(curve (y-b)+1/10^9)

theorem curve_range {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 7/120) :
    1/4 ≤ curve x ∧ curve x ≤ 1/3 := by
  unfold curve
  constructor
  · linarith only [hi,sq_nonneg x]
  linarith only [lo,mul_le_mul_of_nonneg_left hi lo]

theorem curve_bound {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 7/120) :
    (1-3*curve x)*(1-2*curve x) ≤ 2*x*curve x := by
  have aux : (23/36-9*x/4)*(1+2*x+6*x*(23/36-9*x/4)) ≤ 2/3 := by
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg x),
      sq_nonneg (x-37/1000),lo,hi]
  unfold curve
  linarith only [mul_le_mul_of_nonneg_left aux lo]

theorem Protected.pivot_lower (f : Protected D e c R g) (h : 1/3 ≤ c) :
    1/16 ≤ pivot c g := by
  have b : 1/16 ≤ base c := by
    rw [base,le_div_iff₀ f.tail_pos]
    unfold tail
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/3) h 2]
  unfold pivot
  linarith only [b,f.initial_cap]

end CernyBudget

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


theorem Scene.weight_curve (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    {D : ℕ → ℚ} (p : Protected (Due M ι J) e C D (Rstar))
    (lo : 1/16 ≤ pivot C (Rstar)) :
    WeightCurve (Due M ι J) C (pivot C (Rstar)) := by
  intro x t due y late hi top time
  let b := pivot C (Rstar)
  change b < y at late
  change y ≤ b+7/120 at hi
  change 1/16 ≤ b at lo
  let z := 2*(y-b)+41/10^6
  have pay : delay C ≤ y := by
    unfold b pivot at late
    linarith only [late,p.small_shift,p.initial_cap]
  have remain : 1-(Rstar)+z ≤ 2*(y-delay C) := by
    unfold z b pivot
    linarith only [p.small_shift]
  by_contra! bad
  have left := sub_nonneg.mpr late.le
  have right : y-b ≤ 7/120 := by linarith only [hi]
  obtain ⟨big,cap⟩ := curve_range left right
  have zl : 4/100000 ≤ z := by unfold z; linarith only [late]
  have cost := (f.pair_tests dur small due time (by linarith only [lo,late]) pay
    (by linarith only [zl] : 2/100000 ≤ z) (by unfold z; linarith only [hi])
    remain bad.le cap).2 big zl (by unfold z; linarith only [lo])
  unfold z at cost
  linarith only [cost,big,curve_bound left right]

end CernyWindows
