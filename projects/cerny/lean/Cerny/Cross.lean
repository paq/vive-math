module

public import Cerny.Cascade

/-!
# Comparing Forward Images and Preimages Across Separated Prices

Overlay the preimages of a higher-price word v onto the image of a lower-price word u.
The summable upper bound is scaled by the ratio of the two prices; the two words need not have the same rank.
-/

@[expose] public section

namespace CernyCross

open Finset CernyRanks CernyReturn CernyFixedDepth CernyFixedReduction
open CernyOverlay CernyScale CernyPriceLimit CernyPriceRank CernyCascade Filter
open scoped Classical Topology

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {p q : ℕ} {u v : List α}
local notation "n" => Fintype.card Q

noncomputable def mixed (M : DFA α Q) (u v : List α) (P R : Mix α) :=
  ∑ a : Q, ∑ b : Q, front M u P a b * back M v R a b

theorem same (P R : Mix α) : mixed M v v P R = overlap M v P R := rfl

theorem product (M : DFA α Q) (u v : List α) (P R : Mix α) :
    mixed M u v P R = P.mean fun z => R.mean fun y =>
      inside (states M (u++z)) (fun x => M.evalFrom x (y++v)) := by
  have factor (a b : Q) : front M u P a b * back M v R a b = P.mean fun z => R.mean fun y =>
      mark (states M (u++z)) a b * kernel (fun x => M.evalFrom x (y++v)) a b := by
    simp_rw [Mix.mul]
    unfold front back
    rw [Mix.mean,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  simp_rw [mixed,factor,Mix.sum]
  apply congrArg P.mean
  funext z
  apply congrArg R.mean
  funext y
  simp [inside,mark,ite_mul,ite_and]

/-- States cannot be eliminated more cheaply than the price specified by the earlier word. -/
theorem direct (hu : Opt M p u) (v z y : List α) :
    (n:ℝ)^2 * inside (states M (u++z)) (fun x => M.evalFrom x (y++v)) ≤
      (p:ℝ)*(v.length + (z.length+y.length:ℝ)) := by
  have e := upper (states M (u++z)) (fun x => M.evalFrom x (y++v))
  rw [states_append] at e
  have sub : (states M (u++z)).card ≤ (states M u).card := by
    rw [← states_append]
    exact run_le ..
  have low := hu (u++z++(y++v))
  rw [cost,cost,List.length_append,List.length_append,List.length_append] at low
  have real : (p:ℝ)*u.length + (n:ℝ)^2*(states M u).card ≤
      (p:ℝ)*(u.length+z.length+(y.length+v.length:ℝ)) +
        (n:ℝ)^2*(states M (u++z++(y++v))).card := by exact_mod_cast low
  have le : ((states M (u++z)).card:ℝ) ≤ (states M u).card := by exact_mod_cast sub
  linarith only [real,mul_le_mul_of_nonneg_left
    (e.trans (sub_le_sub le le_rfl)) (sq_nonneg (n:ℝ))]

theorem bound (hu : Opt M p u) (hv : Opt M (2*q) v) (P R : Mix α) :
    (p:ℝ)*value M q + (q:ℝ)*(n:ℝ)^2*mixed M u v P R ≤
      (p:ℝ)*value M (2*q) + (p:ℝ)*q*(P.length+R.length) := by
  have eq := P.mono fun z => R.mono (direct hu v z)
  rw [product]
  simp only [Mix.add,Mix.mul,Mix.const] at eq
  have fee : (value M q:ℝ) + (q:ℝ)*v.length ≤ value M (2*q) := by exact_mod_cast hv.length
  unfold Mix.length
  linarith only [mul_le_mul_of_nonneg_left eq (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α := ℝ) p)]

/-- Level for testing the product lower bound; when ρ is positive, ranks between δn and (1−δ)n suffice. -/
def Hit (M : DFA α Q) (u v : List α) (q A : ℕ) (d : ℝ) :=
  ∃ P R : Mix α, (q:ℝ)*(P.length+R.length) ≤ A*(n:ℝ)^2 ∧ d*n ≤ (q:ℝ)*mixed M u v P R

variable {d : ℝ} {A : ℕ}

theorem Hit.signal (pos : 0 < p) (hu : Opt M p u) (hv : Opt M (2*q) v)
    (hit : Hit M u v q A d) : CernyPriceIteration.Signal M q (d/p) A := by
  obtain ⟨P,R,cheap,rich⟩ := hit
  have hp : 0 < (p:ℝ) := by exact_mod_cast pos
  rw [CernyPriceIteration.signal_iff]
  apply le_of_mul_le_mul_left _ hp
  have eq : (p:ℝ)*(d/p) = d := by field_simp
  linarith only [bound hu hv P R,mul_le_mul_of_nonneg_left rich (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left cheap hp.le,congrArg (· * (n:ℝ)^3) eq]

attribute [local instance] Sample.inst Sample.eqQ

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}
variable {a : ℕ → Sample.{u,v}} {f : ℕ → ℝ}

theorem valley (h : Limit F a f) {c : ℝ} (hc : 0 < c) (hp : 0 < p) (L : ℕ) :
    ∃ i ≥ L, ∀ A : ℕ, ∀ᶠ k in atTop, ∀ u v : List (a k).α, Opt (a k).M p u →
      Opt (a k).M (2*2^i) v → ¬ Hit (a k).M u v (2^i) A (c/((i:ℝ)+1)) := by
  obtain ⟨i,hi,small⟩ := h.valley (by positivity : (0:ℝ) < c/p) L
  have lt : gap f i < c / ((i:ℝ)+1)/p := by rwa [div_right_comm]
  refine ⟨i,hi,fun A => ?_⟩
  filter_upwards [h.no_signal lt A] with k bad
  exact fun _ _ hu hv hit => bad (hit.signal hp hu hv)

/-- An overlap of n/(2^i (i+1)) per level suffices.
    No relation is assumed between j and i beyond their ordering. -/
def Test : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, ∃ j ≥ J, ∃ c : ℝ, 0 < c ∧
    ∀ i ≥ j, ∃ A N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      Strong α Q M → Sync M → N ≤ Fintype.card Q →
      ∀ u v, Opt M (2*2^j) u → Opt M (2*2^i) v → Middle M δ u → Middle M δ v →
        Hit M u v (2^i) A (c/((i:ℝ)+1))

theorem subcubic (test : Test.{u,v}) : Subcubic All.{u,v} := by
  by_contra bad
  obtain ⟨a,f,h,_,lo,hi,_⟩ := interior bad
  let δ := min (boundary f/2) ((1-boundary f)/2)
  have dp : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨J,fromJ⟩ := eventually_atTop.mp (ranks h dp)
  obtain ⟨j,hj,c,pos,late⟩ := test δ dp J
  obtain ⟨i,ij,fail⟩ := valley h pos (by positivity : 0 < 2*2^j) j
  obtain ⟨A,N,rule⟩ := late i ij
  obtain ⟨k,H,large,one,two⟩ := ((fail A).and ((h.size.eventually (eventually_ge_atTop N)).and
    ((fromJ j hj).and (fromJ i (hj.trans ij))))).exists
  obtain ⟨u,hu⟩ := optimum (a k).M (2*2^j)
  obtain ⟨v,hv⟩ := optimum (a k).M (2*2^i)
  have mid (w : List (a k).α) (l : (boundary f-δ)*(a k).size < ((states (a k).M w).card:ℝ))
      (r : ((states (a k).M w).card:ℝ) < (boundary f+δ)*(a k).size) :
      Middle (a k).M δ w := by
    have den : 0 ≤ ((a k).size:ℝ) := Nat.cast_nonneg _
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (show δ ≤ boundary f-δ by linarith [show δ ≤ boundary f/2 from min_le_left ..]) den) l.le,
      r.le.trans (mul_le_mul_of_nonneg_right (by
        linarith [show δ ≤ (1-boundary f)/2 from min_le_right ..]) den)⟩
  exact H u v hu hv (rule (a k).M (h.mem k) (a k).sync large u v hu hv
    (mid u (one u hu).1 (one u hu).2) (mid v (two v hv).1 (two v hv).2))

end CernyCross
