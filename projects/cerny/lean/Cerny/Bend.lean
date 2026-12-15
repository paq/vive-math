module

public import Cerny.Singletons
public import Cerny.LossClip

/-!
# Interval Where Independent Sets Exceed One Third

If an independent set at time y has fraction exceeding 1/3, one obtains a word avoiding neighborhoods.
Applying this word to the same set weights with time cost δ gives both rank drop and
residual graph degree at least 2(y−δ) up to error terms.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}


def bend (δ y : ℚ) := 1/3+6*(1/6-y)^2+6*δ*(1/6-y)+1/10^8

def Curved (D : ℚ → ℚ → Prop) (c : ℚ) : Prop :=
  ∀ x t, D x t → ∀ δ, delay c ≤ δ → ∀ y, 0 < y → y ≤ 1/6 → y ≤ height c t →
    1-x ≤ (1-c)*bend δ y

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

theorem Scene.curved (f : Scene M ι π v J) (small : C ≤ 1/2) : Curved (Due M ι J) C := by
  intro x t due δ le y yp yu late
  have hp := sub_pos.mpr f.lt
  have dp := f.model.delay_pos.le.trans le
  have zp : 0 ≤ 1/6-y := by linarith only [yu]
  rcases le_total y δ with early|pay
  · refine (f.model.curve x t due (yp.trans_le late)).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    unfold bend
    linarith only [late,mul_nonneg (sub_nonneg.mpr early) zp]
  by_cases big : (1-C)*(1/3+1/10^8) < 1-x
  case neg =>
    refine (le_of_not_gt big).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    unfold bend
    linarith only [sq_nonneg (1/6-y),mul_nonneg dp zp]
  have wit : Witness (Due M ι J) C y := ⟨x,t,due,late,big⟩
  obtain ⟨s,holes,deg⟩ := f.seed small wit (by linarith only [pay] : 0 ≤ 2*(y-δ))
    (by linarith only [le])
  obtain ⟨A,real,miss⟩ := holes (π M.start)
  let q := 2*(1-C)*(y-δ)-1/10^24
  have loss : mass e (Finset.univ.image A)+q ≤ 1-C := by
    have bound := (mass_mono (by positivity : 0 ≤ e)
      (subset_univ (graph M ι s (π M.start) ∪ Finset.univ.image A))).trans f.univ.le
    unfold q
    linarith only [bound,deg (π M.start),miss,mass_union e
      (graph M ι s (π M.start)) (Finset.univ.image A)]
  have cost := f.step 1
  rw [one_mul,Nat.cast_one,one_mul] at cost
  have budget := cost.trans (mul_le_mul_of_nonneg_right le f.model.tail_pos.le)
  obtain ⟨s',d',δ',m,B,hm,dat,low,old,large,freq,separate⟩ :=
    f.before_return real budget dp pay due late
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let h := (1-C)*(1/2-3*y)
  have hn : 0 ≤ h := mul_nonneg hp.le (by linarith only [yu])
  have cap : h ≤ (1-C)/2 := by unfold h; linarith only [mul_pos hp yp]
  have cut := loss_discount dat low f.univ hn (b := (1-C)*(1/2-y)) (by unfold h; ring)
    (by linarith only [mul_pos hp yp]) B large freq separate
    (fun z edge => (mem_graph.mp edge).1 rfl) loss (by unfold q; linarith only [old])
  apply le_of_mul_le_mul_left _ hp
  unfold bend
  unfold q h at cut
  unfold h at cap
  linarith only [cut,cap,hp,mul_le_mul_of_nonneg_left
    (show 1/2 ≤ 1-C by linarith only [small]) hp.le]

end CernyWindows
