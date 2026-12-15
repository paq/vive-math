module

public import Cerny.CliqueGrowth
public import Cerny.Peak

/-!
# Remaining rank regardless of the avoidance stage

If a suffix has rank g times the core, we can grow a clique using timestamps at each stage
where the neighborhood size strictly exceeds 1−g. If a neighborhood can be avoided along
the way, appending the suffix would lose too many points.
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
local notation "e" => (1/(Fintype.card Q:ℚ))

open CernySurvival
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

open CernyManyInputs


variable {k : ℕ} {q t : ℚ}

private theorem Scene.no_holes (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/2) (time : ℓ ≤ N^2)
    (deg : (1-C)*(1-(Rstar))+1/10^9 ≤ mass e (graph M ι s (π M.start))) :
    ¬ CernyCliqueGrowth.Avoid M ι e ℓ s (1/10^24) := by
  intro hit
  obtain ⟨A,w,len,act,upper⟩ := hit.rank (by positivity) (π M.start)
  obtain ⟨F,path⟩ := CernyHoles.path M ι ℓ
  have step := f.stay dur small path (i := 1) (by simpa)
  have low := (le_div_iff₀ (sub_pos.mpr f.lt)).mp
    (show (Rstar)-1/10^16 ≤ CernyHoles.size e F 1/(1-C) by linarith only [step])
  have le := path.min 1 A ⟨w,by simpa using len,act⟩
  have cmp : CernyHoles.size e F 1 ≤ mass e (Finset.univ.image A) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)
  rw [f.univ] at upper
  linarith only [low,cmp,upper,deg,f.model.pos]

private theorem Scene.small_due (f : Scene M ι π v J)
    (due : Due M ι J x ((L:ℚ)/(N:ℚ)^2-21/(J:ℚ))) : L ≤ N^2 := by
  have jp : 0 < J := by have := f.ready.scale; omega
  have np := jp.trans_le f.size
  have upper := (div_le_iff₀ f.model.tail_pos).mp (f.model.cap _ _ due)
  have bound : (L:ℚ)/(N:ℚ)^2 ≤ 1 := by
    unfold head tail at upper
    rw [show (21:ℚ)/J = 21*(1/J) by ring] at upper
    linarith only [upper,f.ready.tiny]
  rw [div_le_one (by positivity)] at bound
  exact_mod_cast bound

/-- Allocate the same time to each of the k merges. -/
theorem Scene.crowding (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/2) (due : Due M ι J x t)
    (steps : 1 ≤ k) (accurate : (k:ℚ)*(3*error) ≤ 1/10^24*pairError)
    (pos : 0 ≤ q) (live : 1-(Rstar) ≤ 2*q)
    (late : (k:ℚ)*(CernyBudget.base C+q+2/10^7)-CernyBudget.base C ≤ height C t) :
    ((k:ℚ)+1)*(1-x-5*error) ≤ 1-C+((k:ℚ)+1)^2*pairError := by
  have kp : (1:ℚ) ≤ k := by exact_mod_cast steps
  have tp := f.model.tail_pos
  have bp : 0 ≤ CernyBudget.base C := by unfold CernyBudget.base; positivity
  have yp : 0 ≤ height C t := le_trans (by
    linarith only [mul_le_mul_of_nonneg_left kp (show 0 ≤ CernyBudget.base C+q+2/10^7
      by positivity),pos]) late
  have copy := due
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  change Apart M ι L S at ind
  have smallL := f.small_due copy
  have jp : 0 < J := by have := f.ready.scale; omega
  have np := jp.trans_le f.size
  obtain ⟨s,t₀,u,d,cal,deg,_⟩ := f.now hs ind (j := 0)
    (by norm_num : ((0:ℕ):ℚ)*delay C ≤ 0) yp
  have high : lower ≤ (d:ℚ)/N := by
    norm_num [CernyOnset.lower,precision]
    linarith only [deg]
  have close : L ≤ s+W := cal.close
  have sl : s ≤ L := ((Nat.le_add_left _ _).trans_eq cal.width).trans cal.inside
  let D := N+v.length
  have travel : D ≤ W := span_large jp _ _
  let mid := s/k - D
  have division : s < k*(mid+D+1) := by
    have a := Nat.lt_mul_div_succ s (show 0 < k by omega)
    exact a.trans_le (Nat.mul_le_mul_left _ (by unfold mid; omega))
  have est : (↑(mid+D+1):ℚ)/(N:ℚ)^2 ≤ (mid:ℚ)/(N:ℚ)^2+2/10^18 := by
    have x : (↑(mid+D+1):ℚ) ≤ (mid:ℚ)+W+W := by
      exact_mod_cast (show mid+D+1 ≤ mid+W+W by unfold D at *; omega)
    have a := div_le_div_of_nonneg_right x (sq_nonneg (N:ℚ))
    rw [add_div,add_div] at a
    linarith only [a,f.small]
  have left : (L:ℚ)/(N:ℚ)^2 ≤ (k:ℚ)*((mid:ℚ)/(N:ℚ)^2+2/10^18)+1/10^18 := by
    have ge : (L:ℚ) ≤ (k:ℚ)*(mid+D+1:ℕ)+(W:ℚ) := by
      exact_mod_cast (show L ≤ k*(mid+D+1)+W by omega)
    have a := div_le_div_of_nonneg_right ge (show 0 ≤ (N:ℚ)^2 by positivity)
    rw [add_div,mul_div_assoc] at a
    linarith only [a,mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (α := ℚ) k),f.small]
  have old := (le_div_iff₀ tp).mp late
  have bd : CernyBudget.base C*tail C = C^2/2 := div_mul_cancel₀ _ tp.ne'
  have room : C^2/2+8/10^8+tail C*q ≤ (mid:ℚ)/(N:ℚ)^2 := by
    have tq : 3/4 ≤ tail C := by unfold tail; linarith only [pow_le_pow_left₀ f.model.pos small 2]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℚ) by linarith only [kp])
    unfold head at old
    linarith only [old,bd,congrArg ((k:ℚ)*·) bd,left,kp,
      mul_le_mul_of_nonneg_left tq (Nat.cast_nonneg (α := ℚ) k),
      show 0 ≤ 21/(J:ℚ) by positivity]
  have enough : W ≤ mid := by
    have le : (W:ℚ)/(N:ℚ)^2 ≤ (mid:ℚ)/(N:ℚ)^2 := by
      linarith only [room,f.small,mul_nonneg tp.le pos,sq_nonneg C]
    rwa [div_le_div_iff_of_pos_right (by positivity),Nat.cast_le] at le
  have paid : mid+D ≤ s/k := by
    have non : 0 < W := by
      have p : 0 < D := by unfold D; omega
      exact p.trans_le travel
    unfold mid at enough ⊢
    omega
  have factor : s/k ≤ s := Nat.div_le_self _ _
  obtain ⟨s₁,t₁,u₁,d₁,first,degree⟩ :=
    f.stage hs (ind.earlier (by omega : mid ≤ L)) pos room
  have bound : s₁ ≤ mid := ((Nat.le_add_left _ _).trans_eq first.width).trans first.inside
  have budget : CernyCliqueGrowth.clock (N+v.length) s₁ 0 k ≤ s+(N+v.length) := by
    have b := (Nat.mul_le_mul_left k (show s₁+D ≤ s/k by omega)).trans
      (Nat.mul_div_le s k)
    simp only [CernyCliqueGrowth.clock,zero_add,one_pow,Finset.sum_const,Finset.card_range,
      smul_eq_mul,mul_one,mul_comm (s₁+(N+v.length))]
    exact b.trans (Nat.le_add_right _ _)
  have firstdeg : (1-C)*(1-(Rstar))+1/10^9 ≤ mass e (graph M ι s₁ (π M.start)) := by
    rw [norm_mass]
    apply le_trans _ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (first.low (π M.start))) (by positivity))
    linarith only [degree,mul_le_mul_of_nonneg_left live (sub_nonneg.mpr f.lt.le)]
  have enoughDeg : 1/10^24 < mass e (graph M ι s₁ (π M.start)) := by
    rw [norm_mass]
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (first.low (π M.start))) (by positivity))
    linarith only [degree,mul_nonneg (sub_nonneg.mpr f.lt.le) pos]
  have fam := covered f.ready f.large f.stable f.core f.sc cal high S ind
  obtain ⟨exc,row,symm,test⟩ :=
    CernySparseCover.prohibited (by positivity : 0 ≤ e) (f.univ.le.trans (sub_le_self _ f.model.pos))
      (by norm_num [error] : 0 ≤ error) (by norm_num [pairError] : 0 ≤ pairError) fam
  by_contra! large
  rw [← f.univ,← f.mass_eq] at large
  have exclude := CernyCliqueGrowth.exclude_of_mass (M := M) (ι := ι) (t := s) (k := k)
    test large
  obtain ⟨ℓ,_,time,_,hole⟩ := CernyCliqueGrowth.geometric f.core f.sc (by positivity)
    (by norm_num [error]) (by norm_num [pairError]) row symm accurate exclude enoughDeg budget
  simp only [zero_mul,add_zero] at hole time
  exact f.no_holes dur small (by omega : ℓ ≤ N^2) firstdeg hole

end CernyWindows
