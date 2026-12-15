module

public import Cerny.ContactWindow
public import Cerny.PairPeak

/-!
# Cost obtained from common neighborhood mass

After sending two states to a target state, we lower-bound the fraction remaining in its neighborhood by 2(y−b).
The independent set fraction is at most (1−2(y−b))/3. Integrating this line over width w
yields an area linear in b and a cost cubic in the core defect.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c b r g w : ℚ} {R : ℕ → ℚ}

def onsetLine (c g : ℚ) := base c + (1-g)/2 + 13/10^6

def ContactLine (D : ℚ → ℚ → Prop) (c b : ℚ) : Prop :=
  ∀ x t, D x t → ∀ y, b < y → y ≤ b+1/12 → y ≤ height c t →
    1-x ≤ (1-c)*((1-2*(y-b))/3)

def contactArea (b w : ℚ) := 1/8-w/6+w^2/6+b*w

theorem Model.contact_area (f : Model D e c) (h : 0 ≤ b) (hw : 0 ≤ w)
    (sw : w ≤ 1/12) (pay : ContactLine D c b) :
    Area D e c r 0 (1/2) (contactArea b w) := by
  rcases le_total (1/6:ℚ) b with large|small
  · apply (f.triangle le_rfl le_rfl (by norm_num)).le f.lt.le
    unfold contactArea
    linarith only [mul_le_mul_of_nonneg_right large hw,sq_nonneg w]
  have mid : b ≤ b+w := by linarith only [hw]
  have up : b+w ≤ 1/2 := by linarith only [small,sw]
  have first := f.triangle (r := r) le_rfl (small.trans (by norm_num)) h
  have line := f.line (r := r) (A := (1+2*b)/3) (B := 2/3) mid (by norm_num)
    (by linarith only [sw]) (fun x t _ due y lt le late => by
      apply (pay x t due y lt (by linarith only [le,sw]) late).trans_eq
      ring)
  have last := f.triangle (r := r) (h.trans mid) le_rfl up
  apply ((first.add line h mid).add last (h.trans mid) up).le f.lt.le
  unfold contactArea
  linarith

def topRank : ℚ := 1+1/10^16

def intercept (w : ℚ) :=
  contactArea ((1-topRank)/2+13/10^6) w + topRank/10^7

def rising (w : ℚ) := (topRank+w)/2 - intercept w + topRank/10^7

def contactCost (c w : ℚ) := (1-c)*(intercept w+rising w*c^2)

/-- Cost difference for a fixed integration width; it decreases as g moves away from its maximum. -/
theorem Model.contact_eq (f : Model D e c) (g w : ℚ) :
    total c g (contactArea (onsetLine c g) w) +
      (1-c)*(topRank-g)*(((1+w)*c^2-w)/2+1/10^7) = contactCost c w := by
  have eq : base c * tail c = c^2/2 := div_mul_cancel₀ _ f.tail_pos.ne'
  have aux := congrArg (fun z => (1-c)*w*z) eq
  unfold total contactCost rising intercept onsetLine contactArea head
  unfold tail at aux ⊢
  linarith only [aux]

def width : ℚ := 33027/500000

theorem contact_cap (lo : 1/3 ≤ c) (hi : c ≤ 1/2) :
    contactCost c width ≤ 109777747/10^9 := by
  let v : ℚ := 473675365/10^9
  have pos : 0 ≤ c+2*v-1 := by unfold v; linarith only [lo]
  have tangent := mul_nonneg (sq_nonneg (c-v)) pos
  unfold contactCost rising intercept contactArea width topRank
  unfold v at tangent
  linarith only [tangent,lo,hi]

theorem Protected.contact_price (f : Protected D e c R g) (h : 1/3 ≤ c)
    (pay : ContactLine D c (onsetLine c g)) :
    Covers D e c g (109777747/10^9) := by
  have pos : 0 ≤ onsetLine c g := by
    have ge := f.pivot_lower h
    unfold pivot at ge
    unfold onsetLine
    linarith only [ge]
  have area := f.toRule.toModel.contact_area (r := g) pos (w := width)
    (by norm_num [width]) (by norm_num [width]) pay
  refine ⟨g,_,le_rfl,by linarith only [f.low],area,?_⟩
  have low := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/3) h 2
  have fee := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr f.lt.le) (sub_nonneg.mpr (show g ≤ topRank from f.initial_cap)))
    (show 0 ≤ ((1+width)*c^2-width)/2+1/10^7 by unfold width; linarith only [low])
  linarith only [fee,f.toRule.toModel.contact_eq g width,contact_cap h f.small]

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

theorem Scene.contact_line (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (dur : Durable M J g) (small : C ≤ 1/2) {D : ℕ → ℚ}
    (p : Protected (Due M ι J) e C D (Rstar)) :
    ContactLine (Due M ι J) C (onsetLine C (Rstar)) := by
  intro x t due y lt hi late
  let b := onsetLine C (Rstar)
  change b < y at lt
  change y ≤ b+1/12 at hi
  have pay : delay C ≤ y := by
    unfold b onsetLine at lt
    linarith only [lt,p.small_shift,p.initial_cap]
  have rate : 2*(y-b)+25/10^6 ≤ 2*(y-delay C)-(1-(Rstar)) := by
    unfold b onsetLine
    linarith only [p.small_shift]
  have mult := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr f.lt.le)
  have live := mul_nonneg (sub_nonneg.mpr f.lt.le) (sub_nonneg.mpr lt.le)
  by_contra! bad
  change (1-C)*((1-2*(y-b))/3) < 1-x at bad
  have ha : 1/10 ≤ 1-x := by
    linarith only [bad,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr f.lt.le), small]
  have bound := f.three_plus hj dur small due late pay ha (by linarith only [live,mult,small])
  linarith only [bad,bound,mult,small]

end CernyWindows
