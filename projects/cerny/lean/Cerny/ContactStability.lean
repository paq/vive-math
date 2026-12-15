module

public import Cerny.ContactLoss
public import Cerny.ContactPrice

/-!
# Necessary Conditions on an Automaton Near the Extremal Cubic Coefficient

Weight each unit of rank by 21n²/200 letters and choose a word minimizing length plus weighted rank.
The further this word's rank is from the core size, the more slack the upper bound gains.
Conversely, small slack yields a large set that is simultaneously hard to merge and hard to avoid.
-/

@[expose] public section

namespace CernyContactLoss

open CernyBudget

variable {D : ℚ → ℚ → Prop} {e c g r b A : ℚ} {R : ℕ → ℚ}

def center : ℚ := 473675365038/10^12

def allowance (c b : ℚ) := 109777746497/10^12 - (c-center)^2/10 - (b-c)/200

theorem curved_cap (lo : 47/100 ≤ c) (hi : c ≤ 1/2) :
    contactCost c width + (c-center)^2/10 ≤ 109777746497/10^12 := by
  have pos : 0 ≤ c+2*center-1-1/4 := by unfold center; linarith only [lo]
  have tangent := mul_nonneg (sq_nonneg (c-center)) pos
  unfold contactCost rising intercept contactArea width topRank center
  unfold center at tangent
  linarith only [tangent,lo,hi,sq_nonneg (c-473675365038/10^12)]

theorem contact (f : Protected D e c R g)
    (lo : 47/100 ≤ c) (high : c ≤ b) (eq : start c r = b)
    (pay : ContactLine D c (onsetLine c g)) :
    ∃ A, Area D e c r 0 (1/2) A ∧
      total c r A + (21/200)*((1-c)*g-(1-b)) ≤ allowance c b := by
  have pos : 0 ≤ onsetLine c g := by
    have ge := f.pivot_lower (by linarith only [lo])
    unfold pivot at ge
    unfold onsetLine
    linarith only [ge]
  refine ⟨_,f.toRule.toModel.contact_area (r := r) pos (w := width)
    (by norm_num [width]) (by norm_num [width]) pay,?_⟩
  have low : 0 ≤ head c - 11/100 := by
    unfold head
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 47/100) lo 2]
  have mu : 0 ≤ 1-c := sub_nonneg.mpr f.lt.le
  have first : 0 ≤ 21/200 - width*tail c/2 := by
    unfold width tail
    linarith only [sq_nonneg c]
  have a := mul_nonneg (sub_nonneg.mpr high) low
  have h := mul_nonneg
    (mul_nonneg mu (sub_nonneg.mpr (show g ≤ topRank from f.initial_cap))) first
  have d := mul_nonneg (mul_nonneg mu (show 0 ≤ topRank-1 by norm_num [topRank]))
    (show 0 ≤ head c-21/200 by linarith only [low])
  have fee := f.toRule.toModel.contact_eq g width
  have gap := curved_cap lo f.small
  subst b
  unfold allowance
  unfold total at fee ⊢
  unfold start at a ⊢
  unfold tail at h fee ⊢
  unfold head at a d fee ⊢
  linarith only [a,h,d,fee,gap]

theorem low_rank (f : Model D e c) (lo : 47/100 ≤ c) (hi : c ≤ 1/2)
    (tiny : g ≤ 667/2000) (high : c ≤ b) (eq : start c r = b) :
    ∃ A, Area D e c r 0 (1/2) A ∧
      total c r A + (21/200)*((1-c)*g-(1-b)) ≤ allowance c b := by
  have area : Area D e c r 0 (1/2) (1/8) :=
    (f.triangle le_rfl le_rfl (by norm_num)).le f.lt.le (by norm_num)
  refine ⟨_,area,?_⟩
  have head₀ : 11/100 ≤ head c := by
    unfold head
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 47/100) lo 2]
  have a := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr head₀)
  have delta := mul_le_mul (show 1/2 ≤ 1-c by linarith only [hi])
    (show 3/5 ≤ 1-g by linarith only [tiny]) (by norm_num) (sub_nonneg.mpr f.lt.le)
  have raw : total c 1 (1/8) ≤ 111/1000 :=
    (raw_anti lo).trans (by norm_num [total,head,tail])
  have e₂ := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  subst b
  unfold total at raw ⊢
  unfold start at a ⊢
  unfold allowance center
  linarith only [a,delta,raw,e₂,hi,lo]

end CernyContactLoss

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

open CernyContactLoss
variable {w : List α}
local notation "B" => defect (Fintype.card Q) (Finset.card (states M w))

omit [Fintype X] [DecidableEq X] in
theorem Scene.short_core (f : Scene M ι π v J) : 1000*v.length ≤ N^2 := by
  have jp : 1000 ≤ J := le_trans (by norm_num [precision] : 1000 ≤ precision) f.ready.fine
  have l : v.length ≤ W :=
    (by omega : v.length ≤ N+v.length).trans (span_large (by omega) _ _)
  exact (Nat.mul_le_mul jp l).trans f.stable.bounded

omit [DecidableEq X] in
theorem Scene.best_rank (f : Scene M ι π v J) (opt : Best M w) :
    (states M w).card ≤ Fintype.card X := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have early := f.short_core
  have pos : 0 < N^2 := pow_pos np _
  have h : (states M (w++v)).card = (states M w).card := by
    simpa using opt.keep [] v (by simp only [List.length_nil]; omega)
  rw [← h,f.core.card,states,run_append]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

omit [DecidableEq X] in
theorem Scene.exchange (f : Scene M ι π v J) (dur : Durable M J g) (opt : Best M w) :
    (w.length:ℚ) ≤ (1/(J:ℚ)+(21/200)*((1-C)*(Rstar)-(1-B)))*(N:ℚ)^3 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have eq : (1-C)*(Rstar)=1-defect N (states M g).card := mul_div_cancel₀ _ (sub_pos.mpr f.lt).ne'
  rw [eq,defect_eq np (Finset.card_le_univ _),defect_eq np (Finset.card_le_univ _)]
  have limit := initial_cost f.ready.scale f.large dur.1
  have score : 200*(w.length:ℚ) + 21*(N:ℚ)^2*(states M w).card ≤
      200*(g.length:ℚ) + 21*(N:ℚ)^2*(states M g).card := by
    exact_mod_cast (show 200*w.length + 21*N^2*(states M w).card ≤
      200*g.length + 21*N^2*(states M g).card from opt g)
  have shift (r : ℕ) : (r:ℚ)/N*(N:ℚ)^3 = r*(N:ℚ)^2 := by field_simp
  rw [add_mul,mul_assoc,sub_mul,shift,shift]
  linarith only [limit,score]

theorem Scene.stable_cost (f : Scene M ι π v J) (dur : Durable M J g) (hj : CernyContact.classes ≤ J)
    (lo : 47/100 ≤ C) (hi : C ≤ 1/2) (opt : Best M w) :
    ResetBound M J (allowance C B) := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let r := (1-B)/(1-C)
  have pos : 0 ≤ r := div_nonneg (sub_nonneg.mpr (defect_le_one np _)) (sub_pos.mpr f.lt).le
  have eq : start C r = B := by
    unfold start r
    rw [mul_div_cancel₀ _ (sub_pos.mpr f.lt).ne']
    ring
  have high : C ≤ B := CernyRates.fraction_mono np (f.best_rank opt)
  have q : ∃ A, Area (Due M ι J) e C r 0 (1/2) A ∧
      total C r A + (21/200)*((1-C)*(Rstar)-(1-B)) ≤ allowance C B := by
    rcases le_total (Rstar) (667/2000) with tiny | live
    · exact low_rank f.model lo hi tiny high eq
    obtain ⟨F,path⟩ := CernyHoles.path M ι E
    have p := f.protected dur hi path live
    exact contact p lo high eq (f.contact_line hj dur hi p)
  obtain ⟨A,area,lim⟩ := q
  obtain ⟨u,cost,z,reset⟩ := after_prefix f.ready.scale f.stable f.core f.reset
    eq.le (f.model.integrate pos area)
  refine ⟨u,?_,z,reset⟩
  apply (cost.trans (add_le_add (f.exchange dur opt) le_rfl)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (24:ℚ)/J = 24*(1/J) by ring,show (25:ℚ)/J = 25*(1/J) by ring]
  linarith only [lim]

theorem Scene.stability (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (lo : 47/100 ≤ C) (hi : C ≤ 1/2) (opt : Best M w) :
    ResetBound M J (allowance C B) := by
  obtain ⟨g,dur⟩ := CernySurvival.choose M (by have := f.ready.scale; omega : 0 < J)
  exact f.stable_cost dur hj lo hi opt

omit [DecidableEq X] in
theorem Scene.point_gap (f : Scene M ι π v J) (opt : Best M w) :
    ∃ U, Persistent M v U ∧ defect N U.card - C ≤ 3*(B-C) := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have t := f.short_core
  have pos : 0 < N^2 := pow_pos np _
  obtain ⟨U,p,b⟩ := opt.common (by omega : 200*v.length < 21*N^2)
  refine ⟨U,p,?_⟩
  rw [f.core.card]
  have q := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr b)
    (Nat.cast_nonneg N)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,mul_div_assoc] at q
  push_cast at q
  linarith only [q,defect_eq np (Finset.card_le_univ (states M v)),
    defect_eq np (Finset.card_le_univ (states M w)),defect_eq np (Finset.card_le_univ U)]

/-- Converts the coefficient slack into the size of a set constraining all words simultaneously. -/
theorem Scene.boundary (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (lo : 47/100 ≤ C) (hi : C ≤ 1/2) :
    ∃ U, Persistent M v U ∧
      ResetBound M J (109777746497/10^12 - (C-center)^2/10 - (defect N U.card-C)/600) := by
  obtain ⟨w,opt⟩ := exists_best M
  obtain ⟨U,p,drop⟩ := f.point_gap opt
  obtain ⟨z,cost,q,reset⟩ := f.stability hj lo hi opt
  refine ⟨U,p,z,cost.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),q,reset⟩
  unfold allowance
  linarith only [drop]

private theorem less {k n i : ℕ} (hn : 100 ≤ n) (many : k*(k-1) ≤ 20*i)
    (small : 100*i ≤ n^2) : 50*k ≤ 23*n := by
  by_contra! big
  have lower := Nat.mul_le_mul big.le (by omega : 45*n ≤ 100*(k-1))
  nlinarith only [lower,many,small,show 0 < n^2 from pow_pos (by omega) _]

/-- Case where all pairs of states in the core can be merged using at most n²/100 short words. -/
theorem Scene.pair_cover {I : Type*} [Fintype I] (f : Scene M ι π v J)
    (hj : CernyContact.classes ≤ J) (lo : 47/100 ≤ C) (hi : C ≤ 1/2)
    (count : 100*Fintype.card I ≤ N^2) (words : I → List α)
    (short : ∀ i, 2*(words i).length ≤ N^2)
    (all : ∀ x ∈ states M v, ∀ y ∈ states M v, x ≠ y →
      ∃ i, M.evalFrom x (words i) = M.evalFrom y (words i)) :
    ResetBound M J (10972/10^5) := by
  obtain ⟨U,p,z,cost,q,reset⟩ := f.boundary hj lo hi
  have n : 100 ≤ N := f.ready.scale.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans f.large)
  have np : 0 < N := by omega
  have num := p.cover f.short_core words short (fun x hx y hy => all x (p.sub hx) y (p.sub hy))
  have small := less n num count
  have l : (U.card:ℚ)/N ≤ 23/50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm]
    exact_mod_cast small
  refine ⟨z,cost.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),q,reset⟩
  linarith only [l,hi,sq_nonneg (C-center),defect_eq np (Finset.card_le_univ U)]

omit [Fintype X] [DecidableEq X] in
/-- Merge each pair within n²/2 steps; different pairs may use different words. -/
theorem Scene.one_pair (f : Scene M ι π v J) (x y : Q) :
    ∃ u, 2*(List.length u) ≤ N^2 ∧ M.evalFrom x u = M.evalFrom y u := by
  have ex : ∃ t, Merges M t x y := ⟨_,pair_time M f.reset x y⟩
  have hit := Nat.find_spec ex
  obtain ⟨u,hu,eq⟩ := hit
  refine ⟨u,?_,eq⟩
  by_cases z : Nat.find ex = 0
  · omega
  obtain ⟨path⟩ := shortestPath_exists (Nat.find_spec ex) (Nat.find_min ex (by omega))
  obtain ⟨H,_,_,low,_⟩ := CernyFibreTime.suffix_graph path le_rfl
  have high := sum_le_sum (s := Finset.univ) (fun q _ => Finset.card_le_univ (H q))
  rw [sum_const,card_univ,smul_eq_mul,← sq] at high
  exact (Nat.mul_le_mul_left 2 hu).trans (low.trans high)

end CernyWindows
