module

public import Cerny.Sandwich

/-!
# Early and late images in the same automaton

X = Qv is a minimum-rank image at an early time t, and Y = Qw is the image of a word minimizing length plus rank.
Mapping states of Y into X is injective, while returning from X to Y is surjective.
In a round trip, even making the intermediate word long can lose only an arbitrarily small linear fraction of states.
-/

@[expose] public section

namespace CernyCoupled

open Finset CernyRanks CernyReturn CernyTransport
open CernyFixedDepth CernyFixedReduction CernyRankWindows CernySparseCore CernySandwich
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {j a b c t P : ℕ} {v w : List α}

structure Data (M : DFA α Q) (j a b c t P : ℕ) (v w : List α) : Prop where
  early : Minimum M t v
  low : Fintype.card Q^2 / c ≤ t
  stable : Stable M t b
  sparse : ∀ x, b*(graph M (Subtype.val : ↥(states M v) → Q) (Fintype.card Q^2/a) x).card <
    Fintype.card Q
  late : Window M b P w
  big : Fintype.card Q < j*rest M w
  room : b*(Fintype.card Q+t) ≤ P
  price : Fintype.card Q^2 / CernySandwich.scale j b ≤ P
  upper : 2*j*P ≤ Fintype.card Q^2

theorem Data.injective (h : Data M j a b c t P v w)
    (z : List α) (len : z.length+t ≤ P) :
    Set.InjOn (fun x => M.evalFrom x (z++v)) (states M w) :=
  h.late.best.right _ (by rw [List.length_append]; have := h.early.short; omega)

theorem Data.surjective (h : Data M j a b c t P v w)
    (z : List α) (len : z.length+t ≤ P) :
    run M (states M v) (z++w) = states M w := by
  rw [states,← run_append,← List.append_assoc]
  exact h.late.best.left _ (by rw [List.length_append]; have := h.early.short; omega)

/-- Passes through X mid-way, using at most b times quadratic time in total before and after. -/
theorem Data.round_trip (h : Data M j a b c t P v w) (hb : 0 < b)
    (l r : List α) (len : l.length+t+r.length ≤ b*Fintype.card Q^2) :
    b*(states M w).card ≤
      b*(run M (run M (states M w) (l++v)) (r++w)).card + 2*Fintype.card Q := by
  have near := h.late.near hb (l++v++r) (by
    rw [List.length_append,List.length_append]
    have := h.early.short
    omega)
  simpa only [states,run_append] using near

theorem Data.large (h : Data M j a b c t P v w) (hb : 0 < b) :
    Fintype.card Q < j*(states M v).card := by
  have le : t ≤ P := (Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_left _ hb).trans h.room)
  have sub := run_le M (states M v) ([]++w)
  rw [h.surjective [] (by simpa using le)] at sub
  exact h.big.trans_le (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans sub))

def cell (M : DFA α Q) (v w : List α) (p : Q) :=
  (states M v).filter fun x => M.evalFrom x w = p

/-- Every cell meets the image of any short word that leaves X and returns to it. -/
theorem Data.hit (h : Data M j a b c t P v w)
    {p : Q} (hp : p ∈ states M w) (z : List α) (len : z.length+2*t ≤ P) :
    ∃ x ∈ run M (states M v) (z++v), x ∈ cell M v w p := by
  rw [← h.surjective (z++v) (by rw [List.length_append]; have := h.early.short; omega),
    run_append] at hp
  obtain ⟨x,hx,eq⟩ := mem_image.mp hp
  refine ⟨x,hx,mem_filter.mpr ⟨?_,eq⟩⟩
  rw [run_append] at hx
  exact (image_mono _ (subset_univ _)) hx

theorem disjoint {p q : Q} (ne : p ≠ q) :
    Disjoint (cell M v w p) (cell M v w q) := by
  refine disjoint_left.mpr (fun _ hx hy => ne ?_)
  exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

theorem Data.many (h : Data M j a b c t P v w) :
    Fintype.card Q < 2*j*((states M w).filter fun p => (cell M v w p).card ≤ 2*j).card := by
  let C (p : Q) := (cell M v w p).card
  have sum : (states M v).card = ∑ p ∈ states M w, C p :=
    card_eq_sum_card_fiberwise (f := fun x => M.evalFrom x w)
      (fun x _ => mem_image_of_mem _ (mem_univ x))
  have aux : 2*j*(states M w).card ≤
      (∑ p ∈ states M w, C p) + 2*j*((states M w).filter fun p => C p ≤ 2*j).card := by
    calc
      _ = ∑ _p ∈ states M w, 2*j := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ p ∈ states M w, (C p + if C p ≤ 2*j then 2*j else 0) := by
        apply sum_le_sum
        intro p _
        split <;> omega
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ (2*j)]
  rw [← sum] at aux
  have rank := h.big.trans_le (Nat.mul_le_mul_left j (Nat.sub_le (states M w).card 1))
  change Fintype.card Q < 2*j*((states M w).filter fun p => C p ≤ 2*j).card
  linarith only [aux,rank,card_le_univ (states M v)]

omit [Fintype Q] [DecidableEq Q] in
/-- Selects two distinct times in the same automaton; a does not depend on the precision b. -/
theorem obstruction (bad : ¬ Subcubic All.{u,v}) :
    ∃ j a, 0 < j ∧ 0 < a ∧ ∀ b, 0 < b → ∃ c, 0 < c ∧
      ∀ N, ∃ (α : Type u) (Q : Type v) (_ : Fintype Q) (_ : DecidableEq Q) (M : DFA α Q),
        Strong α Q M ∧ Sync M ∧ N ≤ Fintype.card Q ∧ Slow M j ∧
        ∃ t P v w, Data M j a b c t P v w := by
  obtain ⟨j,a,hj,ha,all⟩ := general_obstruction bad
  refine ⟨j,a,hj,ha,fun b hb => ?_⟩
  let s := CernySandwich.scale j b
  have sp : 0 < s := by unfold s CernySandwich.scale; positivity
  obtain ⟨c,hc,get⟩ := all (s*b) (by positivity)
  refine ⟨c,hc,fun N => ?_⟩
  obtain ⟨α,Q,_,_,M,conn,hs,big,slow,t,v,early,low,time,stable,_,sparse⟩ :=
    get (max N (s*b^2))
  obtain ⟨n1,n2⟩ := max_le_iff.mp big
  obtain ⟨P,w,price,upper,late,hard⟩ := slow_window hs slow hj hb n2
  have room : b*(Fintype.card Q+t) ≤ P := by
    apply le_trans _ price
    rw [Nat.le_div_iff_mul_le sp]
    linarith only [time]
  have le : b ≤ s*b := Nat.le_mul_of_pos_left _ sp
  exact ⟨α,Q,_,_,M,conn,hs,n1,slow,t,P,v,w,early,low,stable_mono stable le,
    fun x => (Nat.mul_le_mul_right _ le).trans_lt (sparse x),late,hard,room,price,upper⟩

end CernyCoupled
