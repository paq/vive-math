module

public import Cerny.TimeShift

/-!
# Deriving Constraints on Minimum-Rank Sequences

Apply both the neighborhood-avoidance rank upper bound and the injective-independent-set
lower bound to the same sequence of return maps. Rank-drop constraints apply not only at
the final time but also to independent sets from any earlier time.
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

variable {F : ℕ → X → X}

local notation "RR" => fun j => size e F j / (1-C)


theorem Scene.drop (f : Scene M ι π v J) (small : C ≤ 1/2)
    (path : Path M ι E F) (w : Witness (Due M ι J) C y)
    (h : j*delay C ≤ y) (lt : i < j)
    (z : ℚ) (pos : 0 ≤ z) (low : z ≤ 2*(y-j*delay C)) (up : z ≤ (RR) i) :
    z*(2*((RR) i-(1/2-y+j*delay C))-z) ≤
      (RR) i*((RR) i-(RR) (i+1)) + 1/10^20 := by
  obtain ⟨_,_,⟨S,L,hs,_,ind,rfl,rfl⟩,late,big⟩ := w
  have jp := f.ready.scale
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  obtain ⟨s,t,u,d,cal,_,step⟩ := f.now hs ind h late
  obtain ⟨s',t',u',d',earlier,degree,time⟩ := f.then_window hs ind h late
  obtain ⟨data,pr,_,_⟩ := setup jp f.large (coarse J) f.stable f.core earlier
  have dur : (i+1)*E ≤ j*E := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at dur
  have holes := f.avoid cal hs ind (by rw [f.univ,f.mass_eq]; linarith only [big,small]) (by omega)
  have room : i*E+s' ≤ s-E := by
    have close : L ≤ s+W := cal.close
    omega
  have step := path.cost holes room data pr (Nat.le_add_left _ _)
    (one_step M ι π f.core.onto f.sc) (sync M ι π f.reset) (by norm_num)
    (b := (1-C)*(1/2-y+j*delay C)) (by rw [f.univ]; linarith only [degree])
    (mul_nonneg pos hp.le) (by linarith only [degree,mul_le_mul_of_nonneg_right low hp.le])
    ((le_div_iff₀ hp).mp up)
  dsimp only
  field_simp
  have u := pow_le_pow_left₀ (by positivity) f.ready.tiny 2
  have m := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2)
    (show 1/2 ≤ 1-C by linarith only [small]) 2
  linarith only [step,u,m]

theorem Scene.count_inputs (f : Scene M ι π v J)
    (path : Path M ι E F) {q : ℚ} (due : Due M ι J x q)
    (h : j*delay C ≤ y) (top : y ≤ 1/6) (late : y ≤ height C q) :
    1-x ≤ (1-C)*(1/3+(3*((RR) j + mass e (CernyManyInputs.many (F j))/(1-C))-2)*(1/6-y)+1/10^8) := by
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  have hy := (mul_nonneg (Nat.cast_nonneg j) f.model.delay_pos.le).trans h
  have prod := mul_nonneg hp.le hy
  obtain ⟨s,t,u,d,cal,deg,step⟩ := f.now hs ind h late
  obtain ⟨k,hk,A,apart,large,freq⟩ := CernyTrim.family f.ready f.large f.stable f.core
    f.sc f.reset cal S ind (by linarith only [deg,prod])
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have inj (i : Fin k) : Set.InjOn (F j) ↑(A i) := by
    intro x hx y hy eq
    by_contra ne
    obtain ⟨w,hw,real⟩ := path.real j
    exact apart _ _ hx _ hy ne ⟨w,hw.trans step,by rw [real,real,eq]⟩
  have weight := CernyOccupancy.averaged_sharp (by positivity) f.univ
    (b := (1-C)*(1/2-y)) (by linarith only [mul_le_mul_of_nonneg_left top hp.le])
    (by linarith only [prod]) A large (by
      intro u
      have b := freq u
      rw [f.univ] at b
      linarith only [b,deg]) inj
  rw [f.mass_eq,f.univ] at weight
  dsimp only
  field_simp
  unfold CernyHoles.size
  apply le_of_mul_le_mul_left _ hp
  linarith only [weight,sq_nonneg (1-C)]

theorem Scene.occupy (f : Scene M ι π v J)
    (path : Path M ι E F) {q : ℚ} (due : Due M ι J x q)
    (h : j*delay C ≤ y) (top : y ≤ 1/6) (late : y ≤ height C q) :
    1-x ≤ (1-C)*(1/3+(6*(RR) j-2)*(1/6-y)+1/10^8) := by
  have a := f.count_inputs path due h top late
  have hp := sub_pos.mpr f.lt
  have sm := mass_mono (r := e) (by positivity)
    (show CernyManyInputs.many (F j) ⊆ Finset.univ.image (F j) from sdiff_subset)
  have le := div_le_div_of_nonneg_right sm hp.le
  unfold CernyHoles.size at *
  linarith only [a,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr top)) hp.le]

theorem Scene.rule (f : Scene M ι π v J) (small : C ≤ 1/2)
    (p : Path M ι E F) : Rule (Due M ι J) e C (RR) := by
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  refine ⟨f.model,small,fun i => div_nonneg (mass_nonneg (by positivity) _) hp.le,
    (div_le_one hp).mpr ((mass_mono (by positivity) (subset_univ _)).trans f.univ.le),?_,
    fun _ w _ h _ lt z => f.drop small p w h lt z,fun _ _ due _ _ => f.occupy p due⟩
  exact fun _ _ le => div_le_div_of_nonneg_right
    (antitone_nat_of_succ_le (p.mono (by positivity)) le) hp.le

theorem Scene.finish (f : Scene M ι π v J) (p : Path M ι E F)
    (time : j*delay C ≤ 1) (rank : (RR) j ≤ a) (pos : 0 ≤ a) {T : ℚ}
    (covered : Area (Due M ι J) e C a 0 (1/2) T) (cost : total C a T ≤ b) :
    ResetBound M J b := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  obtain ⟨w,hw,act⟩ := p.real j
  refine CernyBudget.realize (z := v ++ w) f.ready.scale f.large f.stable f.core f.reset ?_ ?_
    ((f.model.integrate pos covered).le cost)
  · have hi : (↑(j*E):ℚ)/(N:ℚ)^2 ≤ 1 := (f.step j).trans
      ((mul_le_of_le_one_left f.model.tail_pos.le time).trans (sub_le_self _ (sq_nonneg C)))
    rw [div_le_one (by positivity)] at hi
    have a : j*E ≤ N^2 := by exact_mod_cast hi
    rw [List.length_append]
    exact (by have := f.short; omega : v.length+w.length ≤ 6*N^2).trans
      (Nat.le_mul_of_pos_left _ (by have := f.ready.scale; omega))
  · have eq : states M (v ++ w) = (Finset.univ.image (F j)).image ι := by
      rw [states,run_append]
      change run M (states M v) w = _
      rw [← f.core.range_eq,run,image_image,image_image]
      simp only [Function.comp_def,act]
    rw [eq,card_image_of_injective _ f.core.inj,start]
    have r := (div_le_iff₀ hp).mp rank
    unfold CernyHoles.size at r
    rw [f.mass_eq] at r
    linarith only [r]

end CernyWindows
