module

public import Cerny.Certificate
public import Cerny.CornerScene
public import Cerny.ContactPrice
public import Cerny.Reduction

/-!
# From Interval Verification to Arbitrary Synchronizing Automata

First select a stable core and suffix in a strongly connected automaton, then split by
core defect rate, suffix rank, and independent-set survival time.
Finally add the cost of mapping all states into the sink strongly connected component.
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


theorem Scene.of_cover (f : Scene M ι π v J) (dur : Durable M J g)
    (cov : Covers (Due M ι J) e C (Rstar) goal) : ResetBound M J goal := by
  obtain ⟨r,A,rank,pos,h,k⟩ := cov
  exact f.use_guard dur rank pos h k

theorem Scene.coefficient (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (dur : Durable M J g) : ResetBound M J goal := by
  rcases le_total (1/2 : ℚ) C with hi|small
  · exact f.realize (f.model.raw.le (outside hi))
  obtain ⟨F,path⟩ := CernyHoles.path M ι E
  have rule := f.rule small path
  have apply_bound := f.of_cover dur
  rcases le_total (Rstar) (13/40) with tiny|high
  · exact apply_bound (rule.very_low tiny)
  by_cases eq : (Rstar) ≤ 169/500
  · rcases le_total C (1/50 : ℚ) with h|h
    · exact apply_bound (f.corner dur h high eq (by norm_num) rule.no_late
        (by norm_num) le_rfl (by norm_num))
    exact apply_bound (rule.lower_rank h eq)
  have gt := not_le.mp eq
  have full : Repeated (Due M ι J) e C (fun j => CernyHoles.size e F j / (1-C)) (Rstar) :=
    ⟨f.protected dur small path ((by norm_num : (667:ℚ)/2000 ≤ 169/500).trans gt.le),
      f.curved small,fun _ h _ => f.from_witness small path h⟩
  rcases le_total (1/3 : ℚ) C with big|lo
  · have p := full.toProtected
    exact apply_bound (p.contact_price big (f.contact_line hj dur small p))
  rcases le_total (1/50 : ℚ) C with middle|low
  · by_cases early : Witness (Due M ι J) C (1/500)
    · apply apply_bound
      apply Grid.wide_band full gt
      · norm_num [Grid.val]; exact middle
      · norm_num [Grid.val]; exact lo
      · norm_num [Grid.val]; exact early
      norm_num [Grid.val]; exact rule.no_late
    exact f.realize (rule.low_peak middle early)
  have start : Grid.val 0 ≤ C := by simpa [Grid.val] using f.model.pos
  have finish : C ≤ Grid.val 12000000 := by norm_num [Grid.val]; exact low
  by_cases w310 : Witness (Due M ι J) C (31/1000)
  · apply apply_bound
    apply Grid.from310_band full gt start finish
    · norm_num [Grid.val]; exact w310
    norm_num [Grid.val]; exact rule.no_late
  by_cases w230 : Witness (Due M ι J) C (23/1000)
  · rcases lt_or_ge (729/2000 : ℚ) (Rstar) with tall|short
    · apply apply_bound
      apply Grid.from230_band full tall start finish
      · norm_num [Grid.val]; exact w230
      norm_num [Grid.val]; exact w310
    exact apply_bound (f.corner dur low high short (by norm_num) w310
      (by norm_num) (by norm_num) (by norm_num))
  by_cases w199 : Witness (Due M ι J) C (199/10000)
  · rcases lt_or_ge (47/125 : ℚ) (Rstar) with tall|short
    · apply apply_bound
      apply Grid.from199_band full tall start finish
      · norm_num [Grid.val]; exact w199
      norm_num [Grid.val]; exact w230
    exact apply_bound (f.corner dur low high short (by norm_num) w230
      (by norm_num) (by norm_num) (by norm_num))
  by_cases w179 : Witness (Due M ι J) C (179/10000)
  · rcases lt_or_ge (191/500 : ℚ) (Rstar) with tall|short
    · apply apply_bound
      apply Grid.from179_band full tall start finish
      · norm_num [Grid.val]; exact w179
      norm_num [Grid.val]; exact w199
    exact apply_bound (f.corner dur low high short (by norm_num) w199
      (by norm_num) (by norm_num) (by norm_num))
  by_cases w158 : Witness (Due M ι J) C (79/5000)
  · rcases lt_or_ge (97/250 : ℚ) (Rstar) with tall|short
    · apply apply_bound
      apply Grid.from158_band full tall start finish
      · norm_num [Grid.val]; exact w158
      norm_num [Grid.val]; exact w179
    exact apply_bound (f.corner dur low high short (by norm_num) w179
      (by norm_num) (by norm_num) (by norm_num))
  by_cases w20 : Witness (Due M ι J) C (1/500)
  · rcases lt_or_ge (79/200 : ℚ) (Rstar) with tall|short
    · apply apply_bound
      apply Grid.from20_band full tall start finish
      · norm_num [Grid.val]; exact w20
      norm_num [Grid.val]; exact w158
    exact apply_bound (f.corner dur low high short (by norm_num) w158
      (by norm_num) (by norm_num) (by norm_num))
  exact apply_bound (f.early_band dur low high w20)

end CernyWindows

namespace CernyCubic

open CernyRanks CernyIntervals CernyReturn CernyDegree CernyResolution CernyOnset CernyBudget CernyWindows

universe u v

def onset (J : ℕ) :=
  max (J^3) (cutoff (2*resolution J+2) (divisions (resolution J)) J)

theorem connected {α Q : Type*} [Fintype Q] (M : DFA α Q) (hs : Sync M)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) {J : ℕ} (ready : Ready J) (hj : CernyContact.classes ≤ J)
    (hn : onset J ≤ Fintype.card Q) : ResetBound M J goal := by
  classical
  obtain ⟨large,lim⟩ := max_le_iff.mp hn
  have jp : 0 < J := by have := ready.scale; omega
  obtain ⟨v,st⟩ := stable M ((resolution_pos jp).trans_le (le_divisions _)) lim
  have f : Scene M Subtype.val (toImage M v) v J :=
    ⟨ready,large,st,of_image M v,sc,hs⟩
  obtain ⟨g,dur⟩ := CernySurvival.choose M jp
  exact f.coefficient hj dur

theorem general {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q) (hs : Sync M)
    {J : ℕ} (ready : Ready J) (hj : CernyContact.classes ≤ J)
    (hn : max J (J * onset J) ≤ Fintype.card Q) :
    ∃ w : List α, (w.length : ℚ) ≤ (goal + 26/(J:ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨small,big⟩ := max_le_iff.mp hn
  have jp : 0 < J := by have := ready.scale; omega
  rw [show goal + 26/(J:ℚ) = (goal+5/(J:ℚ)) + 21/J by ring]
  apply CernyReduction.reduce_with M hs _ (by unfold goal; positivity) (onset J) J jp big small
  intro X _ A sync sc n
  rw [show goal+5/(J:ℚ)+20/J = goal+25/J by ring]
  exact connected A sync sc ready hj n

end CernyCubic
