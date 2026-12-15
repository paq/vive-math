module

public import Cerny.Sandwich
public import Cerny.Outside

/-!
# Identity between reset-word cost and preimage imbalance

Express the change in optimal cost upon halving the price in terms of the
preimage imbalance when concatenating two words. Summing over scales yields
the total imbalance available across different prices.
-/

@[expose] public section

namespace CernyScale

open Finset CernyRanks CernyReturn CernyFixedDepth CernySparseCore
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
local notation "n" => Fintype.card Q

/-- Number of states in the image of the first word that enter a preimage of the last word after reading the middle word. -/
def load (u z v : List α) (p : Q) :=
  ((states M u).filter fun x => M.evalFrom x (z++v) = p).card

def deviation (k : ℕ) := (1 - k) + (k - 1)

def distance (u z v : List α) := ∑ p ∈ states M v, deviation (load M u z v p)

theorem mass (u z v : List α) :
    ∑ p ∈ states M v, load M u z v p = (states M u).card := by
  have sub : ∀ x ∈ states M u, M.evalFrom x (z++v) ∈ states M v := by
    intro x _
    rw [DFA.evalFrom_of_append]
    exact mem_image_of_mem _ (mem_univ _)
  simpa [load] using sum_fiberwise_of_maps_to sub (fun _ => (1:ℕ))

theorem support (u z v : List α) :
    ((states M v).filter fun p => 0 < load M u z v p) = states M (u++z++v) := by
  conv_rhs => rw [List.append_assoc,states,run_append]
  ext p
  rw [mem_filter,load,card_pos]
  constructor
  · rintro ⟨_,x,hx⟩
    exact mem_image.mpr ⟨x,mem_of_mem_filter _ hx,(mem_filter.mp hx).2⟩
  · intro hp
    obtain ⟨x,hx,eq⟩ := mem_image.mp hp
    refine ⟨?_,x,mem_filter.mpr ⟨hx,eq⟩⟩
    rw [← eq,DFA.evalFrom_of_append]
    exact mem_image_of_mem _ (mem_univ _)

/-- The difference between the average rank of the two outer words and the composite rank is half the imbalance. -/
theorem distance_eq (u z v : List α) :
    distance M u z v + 2*(states M (u++z++v)).card =
      (states M u).card + (states M v).card := by
  rw [← support, ← mass M u z v, card_filter, mul_sum]
  have h : (states M v).card = ∑ _p ∈ states M v, (1:ℕ) := by simp
  rw [distance,h,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold deviation
  split <;> omega

/-- q is the word-length weight; the price per unit of rank is n²/q. -/
def cost (q : ℕ) (w : List α) := q*w.length + n^2*(states M w).card

noncomputable def value (q : ℕ) := Nat.find
  (show ∃ b, ∃ w, cost M q w = b from ⟨_,[],rfl⟩)

def Opt (q : ℕ) (w : List α) := ∀ z, cost M q w ≤ cost M q z

noncomputable def slack (q : ℕ) (w : List α) := cost M q w - value M q

variable {M} {q j t : ℕ} {u v : List α}

theorem minimum (M : DFA α Q) (q : ℕ) : ∃ w, cost M q w = value M q :=
  Nat.find_spec (show ∃ b, ∃ w, cost M q w = b from ⟨_,[],rfl⟩)

theorem lower (M : DFA α Q) (q : ℕ) (w : List α) : value M q ≤ cost M q w :=
  Nat.find_min' _ ⟨w,rfl⟩

theorem optimum (M : DFA α Q) (q : ℕ) : ∃ w, Opt M q w := by
  obtain ⟨w,h⟩ := minimum M q
  exact ⟨w,fun z => h.le.trans (lower M q z)⟩

theorem Opt.eq (h : Opt M q v) : cost M q v = value M q := by
  obtain ⟨w,hw⟩ := minimum M q
  exact le_antisymm ((h w).trans hw.le) (lower M q v)

theorem Opt.zero (h : Opt M q v) : slack M q v = 0 := by simp [slack,h.eq]

theorem cap (M : DFA α Q) (q : ℕ) : value M q ≤ n^3 := by
  simpa [cost,states,run,pow_succ] using lower M q []

theorem value_mono (M : DFA α Q) : Monotone (value M) := by
  intro a b le
  obtain ⟨v,h⟩ := minimum M b
  rw [← h]
  exact (lower M a v).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

theorem slack_eq (M : DFA α Q) (q : ℕ) (w : List α) :
    slack M q w + value M q = cost M q w := Nat.sub_add_cancel (lower M q w)

/-- Holds for any two words, subtracting both excesses over optimal cost and the middle word length. -/
theorem identity (M : DFA α Q) (q : ℕ) (u z v : List α) :
    n^2 * distance M u z v + 2*value M q + 2*slack M q (u++z++v) =
      2*value M (2*q) + slack M (2*q) u + slack M (2*q) v + 2*q*z.length := by
  have l := slack_eq M (2*q) u
  have r := slack_eq M (2*q) v
  have c := slack_eq M q (u++z++v)
  simp only [cost,List.length_append] at l r c
  linarith only [l,r,c,congrArg (n^2 * ·) (distance_eq M u z v)]

/-- Restricted to optimal words, the imbalance usable at that price has a uniform upper bound. -/
theorem step (hu : Opt M (2*q) u) (hv : Opt M (2*q) v) (z : List α) :
    2*value M q + n^2 * distance M u z v ≤ 2*value M (2*q) + 2*q*z.length := by
  have h := identity M q u z v
  rw [hu.zero,hv.zero] at h
  omega

/-- The maximum is attained whenever the composite word is optimal, for any split. -/
theorem sharp (M : DFA α Q) (q : ℕ) :
    ∃ w, ∀ u v, w = u++v →
      n^2 * distance M u [] v + 2*value M q =
        2*value M (2*q) + slack M (2*q) u + slack M (2*q) v := by
  obtain ⟨w,h⟩ := optimum M q
  refine ⟨w,?_⟩
  rintro u v rfl
  simpa [h.zero] using identity M q u [] v

/-- At the first two prices, the optimal value determines the reset threshold itself. -/
theorem start (hs : Sync M) (small : q ≤ 2) :
    ∃ w : List α, (∃ p, ∀ x, M.evalFrom x w = p) ∧
      q*w.length + n^2 = value M q := by
  obtain ⟨v,h⟩ := optimum M q
  obtain ⟨w,len,p,hp⟩ := after M hs v
  have one : (states M w).card = 1 := by
    have eq : states M w = {p} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_image.mpr ⟨M.start,mem_univ _,hp _⟩,?_⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact hp _
    rw [eq,card_singleton]
  refine ⟨w,⟨p,hp⟩,?_⟩
  have non := card_pos.mpr (states_nonempty M v)
  have r : rest M v + 1 = (states M v).card := by unfold rest; omega
  have bound := Nat.mul_le_mul_left (rest M v)
    ((Nat.mul_le_mul_right _ small).trans (twice_pairs n))
  have eq := h.eq
  have lo := lower M q w
  rw [cost,one,mul_one] at lo
  rw [cost,← r] at eq
  exact le_antisymm (by linarith only [eq,bound,Nat.mul_le_mul_left q len]) lo

/-- The length of an optimal word is also bounded by a single scale step. -/
theorem Opt.length (h : Opt M (2*q) v) :
    value M q + q*v.length ≤ value M (2*q) := by
  rw [← h.eq]
  have low := lower M q v
  unfold cost at *
  linarith only [low]

theorem Opt.hard (h : Opt M q v) (z : List α) (short : q*z.length < n^2) :
    (states M v).card ≤ (run M (states M v) z).card := by
  rw [run,states_append]
  by_contra! lt
  have less := Nat.mul_le_mul_left (n^2) lt
  rw [Nat.mul_succ] at less
  have test := h (v++z)
  rw [cost,cost,List.length_append,mul_add] at test
  omega

theorem Opt.large (h : Opt M q v) (hs : Sync M) (late : Slow M j) (hj : 2*j ≤ q) :
    n < j * rest M v := by
  by_contra! small
  obtain ⟨w,len,hp⟩ := after M hs v
  have fee := h.eq.le.trans (cap M q)
  have head : 2*j*v.length ≤ n^3 :=
    (Nat.mul_le_mul_right _ hj).trans ((Nat.le_add_right _ _).trans fee)
  apply late
  exact ⟨w,by linarith only [head,Nat.mul_le_mul_left j len,
    Nat.mul_le_mul small (twice_pairs n)],hp⟩

theorem cost_end (M : DFA α Q) (q : ℕ) (u z v : List α) :
    2 * value M q + n^2 * distance M u z v ≤
      2 * value M (2*q) + slack M (2*q) u + slack M (2*q) v + 2*q*z.length := by
  have e := identity M q u z v
  omega

/-- Simultaneous bound for arbitrary triples of words across all scales 0 through k−1. -/
theorem total (M : DFA α Q) (b k : ℕ) (l z r : ℕ → List α) :
    2 * value M b + n^2 * ∑ i ∈ range k, distance M (l i) (z i) (r i) ≤
      2 * value M (b*2^k) + ∑ i ∈ range k,
        (slack M (2*(b*2^i)) (l i) + slack M (2*(b*2^i)) (r i) +
          2*(b*2^i)*(z i).length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have c := cost_end M (b*2^k) (l k) (z k) (r k)
    rw [show b*2^(k+1)=2*(b*2^k) by ring,sum_range_succ,sum_range_succ,mul_add]
    omega

end CernyScale
