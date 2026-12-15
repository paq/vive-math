module

public import Cerny.Trace
public import Cerny.Coupled

/-!
# Simultaneous Constraints on Many Preimages of a Slow Automaton

Fix a denominator for quadratic time. Any shorter image satisfies both the antichain
restriction and the overlap lemma with respect to the same family of preimages, and
is compatible with two images at different times.
-/

@[expose] public section

namespace CernyTraceFamily

open Finset CernyRanks CernyReturn CernyThreshold CernyTrace CernyProfile
open CernyFixedDepth CernyFixedReduction CernySparseCore
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {j T a b c t P : ℕ} {v w u : List α} {R : Finset Q} {q : Q}

/-- The word w defining the preimages and the target state q are fixed before the intermediate image word v. -/
structure Family (M : DFA α Q) (j T : ℕ) (w : List α) (R : Finset Q) : Prop where
  many : Fintype.card Q ≤ 24*j*R.card
  small : ∀ q ∈ R, 1 ≤ (fiber M w q).card ∧ (fiber M w q).card ≤ 12*j
  proper : ∀ q ∈ R, ∃ y, y ∉ fiber M w q
  free : ∀ v : List α, v.length ≤ T → ∀ q ∈ R,
    Free M (states M v) (fiber M w q) (T+Fintype.card Q)

theorem Family.isolated (h : Family M j T w R) (sc : Strong α Q M)
    (len : v.length ≤ T) (hq : q ∈ R) (short : u.length ≤ T+Fintype.card Q)
    {x y : Q} (one : pre M (states M v) (fiber M w q) u = {x})
    (hy : y ∈ states M v) (hit : Merges M T x y) : y = x :=
  (h.free v len q hq).isolated sc (card_pos.mp (h.small q hq).1) short
    (Nat.le_succ _) one hy hit

theorem Family.rich (h : Family M j T w R) (hs : Sync M) (sc : Strong α Q M)
    (len : v.length ≤ T) (hq : q ∈ R) :
    let A := pre M (states M v) (fiber M w q)
    ∃ u z : List α, u.length ≤ Fintype.card Q ∧ z.length ≤ Fintype.card Q ∧
      2 ≤ (A u).card ∧ (A u).card < (A z).card ∧ 3 ≤ (A z).card ∧
      (∃ x, x ∈ A u ∧ x ∈ A z) ∧ ¬ A u ⊆ A z :=
  (h.free v len q hq).triple hs sc (states_nonempty M v) (card_pos.mp (h.small q hq).1)
    (h.proper q hq) (Nat.le_add_left _ _)

def factor (j : ℕ) := 4*j + (12*j)^2 * balanceBound j + 1

def scale (j : ℕ) := 8 * factor j

theorem enough {n : ℕ} (large : scale j ≤ n) :
    CernyProfile.Window j n 1 (2*(n^2/scale j) + n) := by
  let d := factor j
  have pos : 0 < d := Nat.succ_pos _
  have hn : 8*d ≤ n := large
  have low : 8*d*(n^2/scale j) ≤ n^2 := Nat.mul_div_le _ _
  have more : 8*d*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  have small : d*(2*(n^2/scale j)+n+n) < n^2 := by
    have np : 0 < n := by omega
    linarith only [low,more,show 0 < n^2 by positivity]
  constructor
  · exact le_trans (Nat.mul_le_mul_right _ (show 4*j ≤ d by unfold d factor; omega)) small.le
  · rw [mul_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show (12*j)^2*balanceBound j ≤ d by
      unfold d factor; omega)) small

theorem family (hs : Sync M) (sc : Strong α Q M) (hj : 0 < j) (slow : Slow M j)
    (large : scale j ≤ Fintype.card Q) :
    ∃ w R, Family M j (Fintype.card Q^2 / scale j) w R := by
  let n := Fintype.card Q
  let T := n^2 / scale j
  have low (z : List α) (ok : ∃ y, ∀ x, M.evalFrom x z = y) : n^3 ≤ j*z.length :=
    le_of_not_gt fun lt => slow ⟨z,lt.le,ok⟩
  obtain ⟨w,R,num,good⟩ := slow_sperner M hs sc j hj low
  refine ⟨w,R,num,fun q hq => ⟨(good q hq).1,(good q hq).2.1⟩,?_,?_⟩
  · intro q hq
    by_contra! all
    have full := card_le_card (show univ ⊆ fiber M w q from fun y _ => all y)
    rw [card_univ] at full
    have := full.trans (good q hq).2.1
    unfold scale factor at large
    omega
  · intro v len q hq
    exact restrict ((good q hq).2.2 _ (enough large)) (by omega)

omit [Fintype Q] [DecidableEq Q] in
/-- The quadratic times for checking merges and for bounding antichains do not depend on the precision b. -/
theorem obstruction (bad : ¬ Subcubic All.{u,v}) :
    ∃ j a, 0 < j ∧ 0 < a ∧ ∀ b, scale j ≤ b → ∃ c, 0 < c ∧
      ∀ N, ∃ (α : Type u) (Q : Type v) (_ : Fintype Q) (_ : DecidableEq Q) (M : DFA α Q),
        Strong α Q M ∧ Sync M ∧ N ≤ Fintype.card Q ∧ Slow M j ∧
        ∃ t P v w g R, CernyCoupled.Data M j a b c t P v w ∧
          v.length ≤ Fintype.card Q^2/scale j ∧
          Family M j (Fintype.card Q^2/scale j) g R := by
  obtain ⟨j,a,hj,ha,all⟩ := CernyCoupled.obstruction bad
  refine ⟨j,a,hj,ha,fun b large => ?_⟩
  have hp : 0 < scale j := Nat.mul_pos (by decide) (Nat.succ_pos _)
  obtain ⟨c,hc,get⟩ := all b (hp.trans_le large)
  refine ⟨c,hc,fun N => ?_⟩
  obtain ⟨α,Q,_,_,M,sc,hs,big,slow,t,P,v,w,D⟩ := get (max N (scale j))
  obtain ⟨n1,n2⟩ := max_le_iff.mp big
  obtain ⟨g,R,ok⟩ := family hs sc hj slow n2
  refine ⟨α,Q,_,_,M,sc,hs,n1,slow,t,P,v,w,g,R,D,?_,ok⟩
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [mul_comm]
  have small : P ≤ Fintype.card Q^2 :=
    (Nat.le_mul_of_pos_left P (by positivity : 0 < 2*j)).trans D.upper
  exact (Nat.mul_le_mul large (D.early.short.trans (Nat.le_add_left _ _))).trans
    (D.room.trans small)

end CernyTraceFamily
