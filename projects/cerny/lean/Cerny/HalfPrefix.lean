module

public import Cerny.ContactLoss

/-!
# Halving the rank using both ends of a word

Append compressing suffixes of length at most n while possible. Once no such
suffix exists, every state can be avoided, so we prepend words to drop the rank
by one at a time. The combined length of these two phases is bounded in terms
of the product of the rank drops in each phase.
-/

@[expose] public section

namespace CernyHalfPrefix

open Finset CernyRanks CernyReturn CernyContactLoss
open scoped Classical

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] {M : DFA α Q}
variable {S : Finset Q} {v w : List α} {L k : ℕ}

local notation "N" => Fintype.card Q

/-- Single-state case of Szykuła's avoid-or-compress lemma; subtract a constant so the sum over S vanishes. -/
theorem avoid_or_drop (hs : Sync M) (big : 1 < S.card) (x : Q) :
    ∃ u : List α, u.length < N ∧ (x ∉ run M S u ∨ (run M S u).card < S.card) := by
  let h (y : Q) : ℚ := (if y = x then (S.card:ℚ) else 0)-1
  obtain ⟨z,p,eq⟩ := hs
  have non : (S.card:ℚ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have nz : h p ≠ 0 := by
    have gt : (1:ℚ) < S.card := by exact_mod_cast big
    unfold h
    split <;> linarith
  have hit : ∑ q ∈ S, h (M.evalFrom (id q) z) ≠ 0 := by
    simp only [eq,sum_const,nsmul_eq_mul]
    exact mul_ne_zero non nz
  obtain ⟨u,hu,test⟩ := short_detect M S id h ⟨z,hit⟩
  refine ⟨u,hu,?_⟩
  by_contra! bad
  have same := (run_le M S u).antisymm bad.2
  have inj := card_image_iff.mp same
  have at_x : ∑ q ∈ run M S u, h q = 0 := by
    simp [h,sum_sub_distrib,bad.1,same]
  unfold run at at_x
  rw [sum_image inj] at at_x
  exact test at_x

def Avoids (M : DFA α Q) (L : ℕ) :=
  ∀ x : Q, ∃ u : List α, u.length ≤ L ∧ x ∉ states M u

/-- First append words on the right; each step drops the rank by at least 1 or makes every state avoidable. -/
theorem first (hs : Sync M) (hn : 2 ≤ N) (v : List α) :
    ∃ w : List α, (states M w).card ≤ (states M v).card ∧
      w.length ≤ v.length+((states M v).card-(states M w).card)*N ∧
      (2*(states M w).card ≤ N ∨ Avoids M (w.length+N)) := by
  by_cases small : 2*(states M v).card ≤ N
  · exact ⟨v,le_rfl,by simp,Or.inl small⟩
  by_cases ok : Avoids M (v.length+N)
  · exact ⟨v,le_rfl,by simp,Or.inr ok⟩
  unfold Avoids at ok
  push Not at ok
  obtain ⟨x,hx⟩ := ok
  obtain ⟨u,hu,drop⟩ := avoid_or_drop hs (S := states M v) (by omega) x
  have live := hx (v++u) (by rw [List.length_append]; omega)
  have act : states M (v++u) = run M (states M v) u := run_append _ _ _ _
  rw [← act] at drop
  have less := drop.resolve_left (not_not.mpr live)
  obtain ⟨w,le,len,last⟩ := first hs hn (v++u)
  refine ⟨w,le.trans less.le,?_,last⟩
  have diff : (states M v).card-(states M w).card =
      ((states M (v++u)).card-(states M w).card)+((states M v).card-(states M (v++u)).card) := by
    omega
  have pay := Nat.mul_le_mul_right N (show 1 ≤ (states M v).card-(states M (v++u)).card by omega)
  rw [one_mul] at pay
  rw [List.length_append] at len
  rw [diff,Nat.add_mul]
  omega
termination_by (states M v).card

/-- Any word with rank exceeding half the state space has an output with a singleton preimage. -/
theorem prepend (a : Avoids M L) (large : N < 2*(states M w).card) :
    ∃ u, List.length u ≤ L ∧ (states M (u++w)).card < (states M w).card := by
  have b := single_many M univ w
  rw [card_univ] at b
  change 2*(states M w).card ≤ _ at b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (single M univ w).card by omega)
  obtain ⟨u,hu,avoid⟩ := a x
  refine ⟨u,hu,?_⟩
  have lim := single_hits M w (subset_univ (states M u))
  have pos := card_pos.mpr (show (single M univ w \ states M u).Nonempty from
    ⟨x,mem_sdiff.mpr ⟨hx,avoid⟩⟩)
  rw [show run M (states M u) w = states M (u++w) from (run_append M _ _ _).symm] at lim
  change _ ≤ (states M w).card - _ at lim
  omega

theorem last (a : Avoids M L) (w : List α) :
    ∃ z : List α, 2*(states M z).card ≤ N ∧
      z.length ≤ w.length+((states M w).card-N/2)*L := by
  rcases le_or_gt (2*(states M w).card) N with low | hi
  · exact ⟨w,low,Nat.le_add_right _ _⟩
  obtain ⟨u,hu,drop⟩ := prepend a hi
  obtain ⟨z,low,len⟩ := last a (u++w)
  refine ⟨z,low,?_⟩
  have pay := Nat.mul_le_mul_right L (show (states M (u++w)).card-N/2+1 ≤ (states M w).card-N/2
    by omega)
  rw [Nat.succ_mul] at pay
  rw [List.length_append] at len
  omega
termination_by (states M w).card

private theorem product (l m r n : ℕ) (hn : 2 ≤ n) (le : r ≤ m) (up : m ≤ n)
    (large : n < 2*r) :
    16*((l+(m-r)*n)+(r-n/2)*((l+(m-r)*n)+n)) ≤
      16*n*l + n*(2*m-n+5)^2 := by
  let j := r-n/2
  let i := m-r
  have jj : j+1 ≤ n := by omega
  have a : 2*(i+1+j+1) ≤ 2*m-n+5 := by omega
  have am : 16*(j+1)*(i+1) ≤ (2*m-n+5)^2 := by
    have b := Nat.cast_le (α := ℚ) |>.mpr (Nat.pow_le_pow_left a 2)
    push_cast at b
    have aux : 16*((j:ℚ)+1)*(i+1) ≤ ((↑(2*m-n):ℚ)+5)^2 := by
      linarith only [b,sq_nonneg ((i:ℚ)-j)]
    exact_mod_cast aux
  change 16*((l+i*n)+j*((l+i*n)+n)) ≤ _
  nlinarith only [Nat.mul_le_mul_right n am,Nat.mul_le_mul_right l jj,Nat.zero_le n]

/-- Starting from m states, the leading term of the length to reach half rank
is at most n(m−n/2)²/4. -/
theorem half (hs : Sync M) (hn : 2 ≤ N) (v : List α) :
    ∃ z : List α, 2*(states M z).card ≤ N ∧
      16*z.length ≤ 16*N*v.length + N*(2*(states M v).card-N+5)^2 + 16*N^2 := by
  obtain ⟨w,le,len,stop⟩ := first hs hn v
  have top : (states M v).card ≤ N := card_le_univ _
  rcases le_or_gt (2*(states M w).card) N with small | big
  · refine ⟨w,small,?_⟩
    have l := Nat.mul_le_mul_right N ((Nat.sub_le _ _).trans top :
      (states M v).card-(states M w).card ≤ N)
    have pay := Nat.le_mul_of_pos_left v.length (show 0 < N by omega)
    rw [← sq] at l
    rw [Nat.mul_assoc 16 N v.length]
    omega
  obtain ⟨z,low,lastlen⟩ := last (stop.resolve_left big.not_ge) w
  have cost := product v.length _ _ _ hn le top big
  refine ⟨z,low,(Nat.mul_le_mul_left 16 (lastlen.trans
    (Nat.add_le_add len (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _))))).trans
      (cost.trans (Nat.le_add_right _ _))⟩

end CernyHalfPrefix
