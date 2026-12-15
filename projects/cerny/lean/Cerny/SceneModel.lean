module

public import Cerny.Bands
public import Cerny.Windows

/-!
# Cross-Section Upper Bound from Merge-Graph Time

Measuring time in units of 1−c², any independent set surviving past the shifted origin
has size at most (1/2−y) times the core size.
-/

@[expose] public section

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s t u d J L n m R T : ℕ} {x y c a b : ℚ}

theorem defect_eq (np : 0 < n) (mn : m ≤ n) : 1 - defect n m = (m:ℚ)/n := by
  unfold defect
  rw [Nat.cast_sub mn]
  field_simp
  ring

theorem relative (hc : 0 ≤ c) (lt : c < 1) (le : t ≤ L)
    (main : (L:ℚ)/(n:ℚ)^2 ≤ c^2/2+(1+c)*max 0 (x-(1+c)/2)+1/10^16)
    (pos : 0 < y) (pay : y*tail c ≤ (t:ℚ)/(n:ℚ)^2 - head c) :
    1-x ≤ (1-c)*(1/2-y) := by
  have h := (div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr le)
    (show 0 ≤ (n:ℚ)^2 by positivity)).trans main
  unfold tail head at pay
  rw [max_def] at h
  split at h
  · exact le_of_mul_le_mul_left (by linarith only [h,pay]) (by linarith : 0 < 1+c)
  linarith only [pay,h,mul_nonneg pos.le
    (show 0 ≤ 1-c^2 by rw [← one_pow 2,sq_sub_sq]; exact mul_nonneg (by linarith) (by linarith))]

omit [DecidableEq X] in
theorem Scene.mass_eq (f : Scene M ι π v J) (S : Finset X) :
    mass (1/(Fintype.card Q:ℚ)) S = 1-defect (Fintype.card Q) S.card := by
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  rw [norm_mass,defect_eq np ((card_le_univ S).trans (Fintype.card_le_of_surjective _ f.core.onto))]

omit [DecidableEq X] in
theorem Scene.univ (f : Scene M ι π v J) :
    mass (1/(Fintype.card Q:ℚ)) (Finset.univ : Finset X) =
      1-defect (Fintype.card Q) (Fintype.card X) := by rw [f.mass_eq,card_univ]

omit [DecidableEq X] in
theorem Scene.lt (f : Scene M ι π v J) :
    defect (Fintype.card Q) (Fintype.card X) < 1 := by
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have mp : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨π M.start⟩
  rw [← sub_pos,defect_eq np (Fintype.card_le_of_surjective _ f.core.onto)]
  positivity

theorem Scene.model (f : Scene M ι π v J) :
    Model (Due M ι J) (1/(Fintype.card Q:ℚ)) (defect (Fintype.card Q) (Fintype.card X)) := by
  let c := defect (Fintype.card Q) (Fintype.card X)
  have pos : 0 ≤ c := defect_nonneg _ _
  have tp : 0 < tail c := by
    rw [tail,← one_pow 2,sq_sub_sq]
    exact mul_pos (by linarith) (sub_pos.mpr f.lt)
  have curve (x t : ℚ) (due : Due M ι J x t) (late : 0 < height c t) :
      1-x ≤ (1-c)*(1/2-height c t) := by
    obtain ⟨S,L,hs,h,ind,rfl,rfl⟩ := due
    exact relative pos f.lt le_rfl (f.base hs (by omega) ind) late
      (by rw [height,div_mul_cancel₀ _ tp.ne']; linarith only [show 0 ≤ 21/(J:ℚ) by positivity])
  refine ⟨finite f.reset,by positivity,pos,f.lt,?_,curve⟩
  intro x t due
  by_contra! big
  have main := curve x t due (by change 1/2 < height c t at big; linarith)
  obtain ⟨S,L,_,_,_,rfl,_⟩ := due
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  exact (mul_neg_of_pos_of_neg (show 0 < 1-c from sub_pos.mpr f.lt)
    (sub_neg.mpr big)).not_ge ((sub_nonneg.mpr (defect_le_one np _)).trans main)

omit [DecidableEq X] [Fintype X] in
theorem Scene.short (f : Scene M ι π v J) : v.length ≤ Fintype.card Q^2 := by
  have jp : 0 < J := by have := f.ready.scale; omega
  exact (Nat.le_add_left _ _).trans ((span_large jp _ _).trans
    ((Nat.le_mul_of_pos_left _ jp).trans f.stable.bounded))

def ResetBound (M : DFA α Q) (J : ℕ) (T : ℚ) : Prop :=
  ∃ w : List α, (w.length:ℚ) ≤ (T+25/(J:ℚ))*(Fintype.card Q:ℚ)^3 ∧
    ∃ q, ∀ x, M.evalFrom x w = q

theorem Scene.realize (f : Scene M ι π v J)
    (p : Bill (Due M ι J) (1/(Fintype.card Q:ℚ))
      (start (defect (Fintype.card Q) (Fintype.card X)) 1) 1 b) :
    ResetBound M J b := by
  apply CernyBudget.realize (z := v) f.ready.scale f.large f.stable f.core f.reset _ _ p
  · have jp := f.ready.scale
    exact f.short.trans ((by omega : Fintype.card Q^2 ≤ 6*Fintype.card Q^2).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [f.core.card,start]
    linarith

end CernyWindows
