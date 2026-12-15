module

public import Cerny.CostRule
public import Cerny.Occupancy

/-!
# Comparing Degrees Before and After Neighborhood Removal

Even after subtracting the first j rounds of time cost, the degree lower bound at time y−jd
still applies; the origin shift accounts for curve approximation and smoothing errors.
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

omit [DecidableEq X] in
theorem Scene.step (f : Scene M ι π v J) (j : ℕ) :
    (↑(j*E):ℚ)/(N:ℚ)^2 ≤ j*delay C*tail C := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have b := (bounds np (f.ready.fine.trans f.size) f.small (Fintype.card X)).2.2
  have tp : 0 < tail C := by
    rw [tail,← one_pow 2,sq_sub_sq]
    exact mul_pos (by linarith only [defect_nonneg N (Fintype.card X)]) (sub_pos.mpr f.lt)
  rw [Nat.cast_mul,mul_div_assoc,mul_assoc,delay,div_mul_cancel₀ _ tp.ne']
  exact mul_le_mul_of_nonneg_left (b.trans (by linarith)) (Nat.cast_nonneg _)

theorem Scene.budget (f : Scene M ι π v J) (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C) (h : a ≤ y)
    (late : y ≤ height C ((L:ℚ)/(N:ℚ)^2-21/(J:ℚ))) :
    ℓ+W ≤ L ∧ C^2/2+8/10^8+tail C*(y-a) ≤
      (↑(L-(ℓ+W)):ℚ)/(N:ℚ)^2 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have tp := f.model.tail_pos
  have p := (le_div_iff₀ tp).mp late
  unfold head at p
  have z : (ℓ:ℚ)/(N:ℚ)^2+(W:ℚ)/(N:ℚ)^2+
      (C^2/2+8/10^8+tail C*(y-a)) ≤ (L:ℚ)/(N:ℚ)^2 := by
    linarith only [dur,f.small,p,show 0 ≤ 21/(J:ℚ) by positivity]
  have ge : 0 ≤ C^2/2+8/10^8+tail C*(y-a) :=
    add_nonneg (by positivity) (mul_nonneg tp.le (sub_nonneg.mpr h))
  rw [← add_div,← Nat.cast_add] at z
  have l : ℓ+W ≤ L := by
    have b := (le_add_of_nonneg_right ge).trans z
    rw [div_le_div_iff_of_pos_right (by positivity),Nat.cast_le] at b
    exact b
  refine ⟨l,?_⟩
  rw [Nat.cast_sub l,sub_div]
  linarith only [z]

theorem Scene.stage (f : Scene M ι π v J) (hs : 1 < S.card) (ind : Apart M ι L S)
    (hy : 0 ≤ y)
    (late : C^2/2+8/10^8+tail C*y ≤ (L:ℚ)/(N:ℚ)^2) :
    ∃ s t u d, Window M ι v J L s t u d ∧
      2*(1-C)*y+3/10^8 ≤ (d:ℚ)/N := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have tp := f.model.tail_pos
  have ge : (W:ℚ)/(N:ℚ)^2 ≤ (L:ℚ)/(N:ℚ)^2 := by
    linarith only [late,mul_nonneg tp.le hy,f.small,sq_nonneg C]
  rw [div_le_div_iff_of_pos_right (by positivity),Nat.cast_le] at ge
  obtain ⟨s,t,u,d,cal⟩ := f.window ge
  refine ⟨s,t,u,d,cal,?_⟩
  have h := f.time cal hs ind
  dsimp only at h
  unfold tail at late
  apply le_of_mul_le_mul_left _ (show 0 < 1+C by linarith only [f.model.pos])
  linarith only [late,h,f.lt]

theorem Scene.now (f : Scene M ι π v J) (hs : 1 < S.card) (ind : Apart M ι L S)
    (h : j*delay C ≤ y) (late : y ≤ height C ((L:ℚ)/(N:ℚ)^2-21/(J:ℚ))) :
    ∃ s t u d, Window M ι v J L s t u d ∧
      2*(1-C)*y+3/10^8 ≤ (d:ℚ)/N ∧ j*E ≤ s := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have tp := f.model.tail_pos
  have p := (le_div_iff₀ tp).mp late
  unfold head at p
  have ge := (mul_nonneg (Nat.cast_nonneg j) f.model.delay_pos.le).trans h
  obtain ⟨s,t,u,d,cal,deg⟩ := f.stage hs ind ge (by
    linarith only [p,show 0 ≤ 21/(J:ℚ) by positivity])
  refine ⟨s,t,u,d,cal,deg,?_⟩
  have l : (L:ℚ) ≤ s+(W:ℚ) := by exact_mod_cast cal.close
  have k := div_le_div_of_nonneg_right l (show 0 ≤ (N:ℚ)^2 by positivity)
  rw [add_div] at k
  have b : (↑(j*E):ℚ)/(N:ℚ)^2 ≤ (s:ℚ)/(N:ℚ)^2 := by
    linarith only [k,p,f.step j,f.small,sq_nonneg C,show 0 ≤ 21/(J:ℚ) by positivity,
      mul_le_mul_of_nonneg_right h tp.le]
  rw [div_le_div_iff_of_pos_right (by positivity),Nat.cast_le] at b
  exact b

theorem Scene.past (f : Scene M ι π v J) (hs : 1 < S.card) (ind : Apart M ι L S)
    (dur : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C) (h : a ≤ y) (late : y ≤ height C ((L:ℚ)/(N:ℚ)^2-21/(J:ℚ))) :
    ∃ s t u d, Window M ι v J (L-(ℓ+W)) s t u d ∧
      2*(1-C)*(y-a)+3/10^8 ≤ (d:ℚ)/N ∧ ℓ+s+W ≤ L := by
  obtain ⟨le,b⟩ := f.budget dur h late
  obtain ⟨s,t,u,d,cal,deg⟩ := f.stage hs (ind.earlier (Nat.sub_le _ _)) (sub_nonneg.mpr h) b
  exact ⟨s,t,u,d,cal,deg,by have := cal.width; have := cal.inside; omega⟩

theorem Scene.then_window (f : Scene M ι π v J) (hs : 1 < S.card) (ind : Apart M ι L S)
    (h : j*delay C ≤ y) (late : y ≤ height C ((L:ℚ)/(N:ℚ)^2-21/(J:ℚ))) :
    ∃ s t u d, Window M ι v J (L-(j*E+W)) s t u d ∧
      2*(1-C)*(y-j*delay C)+3/10^8 ≤ (d:ℚ)/N ∧ j*E+s+W ≤ L :=
  f.past hs ind (f.step j) h late

end CernyWindows
