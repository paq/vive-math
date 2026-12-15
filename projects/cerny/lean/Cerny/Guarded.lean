module

public import Cerny.Half
public import Cerny.PathRule
public import Cerny.Survival

/-!
# Outputs Preserved Under Core Shifts

Choose a word g once minimum-rank decay becomes small. If its rank exceeds 1/3 of the core,
many outputs have fibers of size at most two, and every short image of the core
hits each such fiber up to at most n/J exceptional outputs.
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

omit [Fintype X] [DecidableEq X] in
theorem Scene.expand_short (f : Scene M ι π v J) {w : List (Short α Q)} (le : w.length ≤ J) :
    (expand v w).length ≤ N^2 := by
  have jp : 0 < J := by have := f.ready.scale; omega
  exact (length_expand _ _).trans ((Nat.mul_le_mul le (span_large jp _ _)).trans f.stable.bounded)

omit [Fintype X] [DecidableEq X] in
theorem Scene.fraction (f : Scene M ι π v J) {a b : ℕ} (le : a ≤ b+N/J) :
    (a:ℚ)/N ≤ (b:ℚ)/N + 1/10^18 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have jp : 0 < J := by have := f.ready.scale; omega
  have l := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr le)
    (Nat.cast_nonneg N)
  rw [Nat.cast_add,add_div] at l
  exact l.trans (add_le_add le_rfl ((fraction_le np jp
    (Nat.div_mul_le_self N J)).trans f.ready.tiny))

theorem Scene.guard (f : Scene M ι π v J) (dur : Durable M J g) :
    ∃ P : Finset X, ∃ H : ℚ, H ≤ mass e P ∧
      (1-C)*(3*(Rstar)-1)+mass e P ≤ 3*H+3/10^18 ∧
      ∀ b : X → X, Realizes M ι (N^2) b → Protect (machine M ι π) e J P (Finset.univ.image b) H := by
  let F (x : X) := M.evalFrom (ι x) g
  let h := (few F 2).card
  obtain ⟨P,lo,up,bound,hit⟩ := small_inputs F 2
  have eq : states M (v ++ g) = Finset.univ.image F := by
    rw [states,run_append]
    change run M (states M v) g = _
    rw [← f.core.range_eq,run,image_image]
    rfl
  have qp : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have len := f.short
  have lim := dur.2 v (by omega)
  rw [eq] at lim
  have cap : (Finset.univ.image F).card ≤ (states M g).card := by
    rw [← eq,states,run_append]
    exact card_le_card (Finset.image_subset_image (subset_univ _))
  refine ⟨P,(h:ℚ)/N,?_,?_,?_⟩
  · rw [norm_mass]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (by positivity)
  · have b := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr bound)
      (Nat.cast_nonneg N)
    push_cast at b
    have q := f.fraction lim
    rw [norm_mass,defect_eq qp (card_le_univ _)]
    have l := defect_eq qp (Fintype.card_le_of_surjective _ f.core.onto)
    have mv : 0 < 1-C := sub_pos.mpr f.lt
    rw [mul_sub,mul_one,← mul_assoc,mul_comm (1-C) 3,mul_assoc,mul_div_cancel₀ _ mv.ne']
    simp only [add_div,mul_div_assoc] at b
    linarith only [l,q,b]
  intro b real
  refine ⟨?_,?_⟩
  · rw [norm_mass]
    have lu := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr up)
      (Nat.cast_nonneg N)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at lu
    linarith
  intro w hw
  obtain ⟨u,hu,act⟩ := real
  let A := (Finset.univ.image b).image (fun x => (machine M ι π).evalFrom x w)
  have eq' : states M (v ++ u ++ expand v w ++ g) = A.image F := by
    rw [states,run_append,run_append,run_append]
    change run M (run M (run M (states M v) u) (expand v w)) g = _
    rw [← f.core.range_eq]
    simp only [run,A,image_image,Function.comp_def,act,F,eval_expand M ι v π f.core.factor]
  have l := dur.2 (v ++ u ++ expand v w) (by
    rw [List.length_append,List.length_append]
    have := f.expand_short hw
    omega)
  rw [eq'] at l
  have j := hit A
  rw [norm_mass]
  exact f.fraction (by change h ≤ (P ∩ A).card+_; omega)

theorem Scene.tests (f : Scene M ι π v J) (cal : Window M ι v J L s t u d) :
    ∃ err, Tests (machine M ι π) (graph M ι s) e ((d:ℚ)/N) err J (resolution J) := by
  obtain ⟨dat,pr,hi,he⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core cal
  have z := (switching f.ready.scale).trans (coarse J)
  exact ⟨_,dat,hi,he,one_step M ι π f.core.onto f.sc,sync M ι π f.reset,pr,
    Nat.le_add_left _ _,by omega,f.ready.moments,by have := f.ready.scale; omega,f.ready.tiny⟩

theorem Scene.use_guard (f : Scene M ι π v J) (dur : Durable M J g)
    (rank : (Rstar) ≤ a) (pos : 0 ≤ a) {T : ℚ}
    (covered : Area (Due M ι J) e C a 0 (1/2) T) (cost : total C a T ≤ b) :
    ResetBound M J b := by
  refine CernyBudget.realize f.ready.scale f.large f.stable f.core f.reset dur.1 ?_
    ((f.model.integrate pos covered).le cost)
  have r := (div_le_iff₀ (sub_pos.mpr f.lt)).mp rank
  unfold start
  linarith only [r]

end CernyWindows
