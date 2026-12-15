module

public import Cerny.CornerTable

/-!
# Coefficients at Small Defect Ratios

Apply the interval bounds from the table to the automaton in both the
four-state-merge window and the three-state-merge window.
-/

@[expose] public section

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


theorem Scene.first_band (f : Scene M ι π v J) (dur : Durable M J g)
    {G r A : ℚ} (small : C ≤ 1/50) (high : G ≤ (Rstar))
    (front : Front (Due M ι J) e C (Rstar) r A)
    (table : Corner.Range (Corner.First G r A) 0 20000) :
    Covers (Due M ι J) e C (Rstar) goal := by
  have hc : C ≤ 1/2 := by linarith
  obtain ⟨l,u,k,lp,lo,hi,up,kp,cost,T,i,m,j,n,fit,a,b⟩ :=
    table (c := C) (by simpa [Corner.val] using f.model.pos)
      (by norm_num [Corner.val]; exact small)
  refine Front.finish f.model front kp ?_ lp lo hi cost
  by_cases light : Light (Due M ι J) C
  · exact Or.inl light
  right
  unfold Light at light
  push Not at light
  obtain ⟨x,t,due,late,big⟩ := light
  obtain ⟨ℓ,s,r,p,choices,budget,holes,deg⟩ := f.quarter_window hi up fit due late big
  rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact f.single_loss hc dur high budget holes deg a
  exact f.single_loss hc dur high budget holes deg b

theorem Scene.second_band (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/50) (high : 13/40 ≤ (Rstar))
    (front : Front (Due M ι J) e C (Rstar) (79/200) (491/500000))
    (wit : Witness (Due M ι J) C (21/2500)) :
    Covers (Due M ι J) e C (Rstar) goal := by
  have hc : C ≤ 1/2 := by linarith
  obtain ⟨l,u,k,lp,lo,hi,up,kp,cost,i,m,trial⟩ :=
    Corner.second (c := C) (by simpa [Corner.val] using f.model.pos)
      (by norm_num [Corner.val]; exact small)
  refine Front.finish f.model front kp (.inr ?_) lp lo hi cost
  have le := Grid.delay_le f.model hi (by linarith only [up]) le_rfl
  have step := f.step 1
  rw [one_mul,Nat.cast_one,one_mul] at step
  unfold Corner.Three at trial
  obtain ⟨s,holes,deg⟩ := f.seed hc wit trial.2.1 (by linarith only [le])
  exact f.single_loss hc dur high
    (step.trans (mul_le_mul_of_nonneg_right le f.model.tail_pos.le)) holes deg trial

/-- Both early-time rank ranges use the same four-state estimate. -/
theorem Scene.early_band (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/50) (high : 13/40 ≤ (Rstar))
    (absent : ¬Witness (Due M ι J) C (1/500)) :
    Covers (Due M ι J) e C (Rstar) goal := by
  have guard : (Rstar) ≤ 21/20 := by
    apply (div_le_iff₀ (sub_pos.mpr f.lt)).mpr
    linarith only [defect_nonneg N (states M g).card,small]
  obtain ⟨F,path⟩ := CernyHoles.path M ι E
  have rule := f.rule (by linarith : C ≤ 1/2) path
  refine f.first_band dur small high ⟨_,guard,by norm_num,le_rfl,?_⟩ Corner.first
  exact (rule.front_gap absent (by norm_num : (0:ℚ) ≤ 21/20) le_rfl (by norm_num)
    (by norm_num)).le f.lt.le (by norm_num [middle])

theorem Scene.corner (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/50) (high : 13/40 ≤ (Rstar)) {r : ℚ}
    (rank : (Rstar) ≤ r) (stop : r ≤ 79/200)
    (absent : ¬Witness (Due M ι J) C b)
    (lo : 0 ≤ b) (up : b ≤ 1/6) (cost : (r-1/3)*b ≤ 491/500000) :
    Covers (Due M ι J) e C (Rstar) goal := by
  obtain ⟨F,path⟩ := CernyHoles.path M ι E
  have rule := f.rule (by linarith : C ≤ 1/2) path
  by_cases wit : Witness (Due M ι J) C (21/2500)
  · exact f.second_band dur small high
      (rule.front_at rank absent (by linarith only [rank,high]) stop lo up cost) wit
  rcases le_total (Rstar) (187/500) with low|tall
  · exact f.first_band dur small high
      (rule.front_at low wit (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) Corner.first
  exact f.first_band dur small tall
    (rule.front_at (rank.trans stop) wit (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) Corner.higher

end CernyWindows
