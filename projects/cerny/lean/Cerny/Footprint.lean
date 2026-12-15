module

public import Cerny.TraceDrop
public import Cerny.Area

/-!
# Suffix Words and Avoidance

Fix a state p. Inserting at most n letters immediately before a suffix word z makes the number
of states in the current image mapping to p different from 1. If 0, one candidate in Qz ∩ B
is eliminated; if at least 2, the current rank decreases. No antichain hypothesis is used.
-/

@[expose] public section

namespace CernyFootprint

open Finset CernyRanks CernyReturn CernyTrace CernyTraceDrop CernyFixedReduction
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {X B : Finset Q} {v z : List α} {k r : ℕ}

theorem target (hs : Sync M) (sc : Strong α Q M) (big : 2 ≤ X.card)
    (p : Q) (z : List α) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      ((pre M X {p} (u++z)).card = 0 ∨ 2 ≤ (pre M X {p} (u++z)).card) := by
  by_contra! all
  by_cases proper : ∃ x, x ∉ pre M univ {p} z
  · apply no_level (X := X) hs sc proper (fun _ => 1) one_ne_zero
    intro u hu
    have count : (pre M X {p} (u++z)).card = 1 := by have := all u hu; omega
    rw [pre_append,sum_const,count,one_smul]
  · push Not at proper
    have full : pre M X {p} ([]++z) = X := by
      ext x
      simp only [List.nil_append,mem_pre]
      exact and_iff_left (mem_pre.mp (proper x)).2
    have low := (all [] (Nat.zero_le _)).2
    rw [full] at low
    omega

theorem peel (hs : Sync M) (sc : Strong α Q M) (big : 2 ≤ (states M v).card)
    (hit : (states M z ∩ B).Nonempty) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      ((states M (v++(u++z)) ∩ B).card < (states M z ∩ B).card ∨
       (states M (v++(u++z))).card < (states M v).card) := by
  obtain ⟨p,hp⟩ := hit
  obtain ⟨u,hu,zero|two⟩ := target hs sc big p z
  · refine ⟨u,hu,Or.inl (card_lt_card ⟨?_,?_⟩)⟩
    · rw [states,run_append,run_append]
      exact inter_subset_inter (image_mono _ (subset_univ _)) (Subset.refl _)
    · intro sub
      have mem := (mem_inter.mp (sub hp)).1
      rw [states,run_append] at mem
      obtain ⟨x,hx,e⟩ := mem_image.mp mem
      have pos := card_pos.mpr (show (pre M (states M v) {p} (u++z)).Nonempty from
        ⟨x,mem_pre.mpr ⟨hx,mem_singleton.mpr e⟩⟩)
      omega
  · refine ⟨u,hu,Or.inr ?_⟩
    rw [states,run_append]
    have h := account M (states M v) {p} u z
    have one : (states M z ∩ {p}).card ≤ 1 :=
      (card_le_card inter_subset_right).trans_eq (card_singleton _)
    change (run M (states M v) (u++z)).card < (states M v).card
    omega

/-- Reuse the same suffix z up to r times; as soon as a candidate is eliminated, return the new suffix. -/
theorem phase (hs : Sync M) (sc : Strong α Q M) (big : r < (states M v).card)
    (hit : (states M z ∩ B).Nonempty) :
    (∃ l : List α, l.length ≤ r*(Fintype.card Q+z.length) ∧
      (states M (v++l)).card + r ≤ (states M v).card) ∨
    (∃ w : List α, w.length ≤ v.length+r*(Fintype.card Q+z.length) ∧
      (states M w ∩ B).card < (states M z ∩ B).card) := by
  induction r with
  | zero => exact Or.inl ⟨[],by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul r]
    rcases ih (by omega) with ⟨l,hl,low⟩ | ⟨w,hw,few⟩
    · by_cases ok : (states M (v++l)).card + (r+1) ≤ (states M v).card
      · exact Or.inl ⟨l,by omega,ok⟩
      obtain ⟨u,hu,less|drop⟩ := peel hs sc (v := v++l) (by omega) hit
      · exact Or.inr ⟨_,by simp only [List.length_append]; omega,less⟩
      · exact Or.inl ⟨l++(u++z),by simp only [List.length_append]; omega,
          by rw [← List.append_assoc]; omega⟩
    · exact Or.inr ⟨w,by omega,few⟩

/-- Fix r in advance, multiplying the time upper bound by r+1 each time a suffix candidate is eliminated. -/
theorem trade (hs : Sync M) (sc : Strong α Q M) (pos : 0 < r)
    (big : r < (states M v).card) (small : (states M z ∩ B).card ≤ k) :
    (∃ l : List α, l.length ≤ (r+1)^k*(v.length+Fintype.card Q+z.length) ∧
      (states M (v++l)).card + r ≤ (states M v).card) ∨
    (∃ w : List α, w.length ≤ (r+1)^k*(v.length+Fintype.card Q+z.length) ∧
      Disjoint (states M w) B) := by
  induction k generalizing z with
  | zero =>
    exact Or.inr ⟨z,by simp,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
  | succ k ih =>
    let base := v.length+Fintype.card Q+z.length
    have pow : 1 ≤ (r+1)^k := Nat.one_le_pow k _ (by omega)
    have enough : (r+1)*base ≤ (r+1)^(k+1)*base := by
      rw [pow_succ, mul_assoc]
      exact Nat.le_mul_of_pos_left _ pow
    by_cases hit : (states M z ∩ B).Nonempty
    · rcases phase hs sc big hit with ⟨l,len,drop⟩ | ⟨w,len,few⟩
      · exact Or.inl ⟨l,le_trans len (le_trans
          (Nat.mul_le_mul (by omega : r ≤ r+1) (by unfold base; omega)) enough),drop⟩
      · have cost : v.length+Fintype.card Q+w.length ≤ (r+1)*base := by
          have one := Nat.le_mul_of_pos_left v.length pos
          unfold base
          rw [Nat.succ_mul r, show v.length+Fintype.card Q+z.length =
            v.length+(Fintype.card Q+z.length) by omega, Nat.mul_add]
          omega
        have room : (r+1)^k*(v.length+Fintype.card Q+w.length) ≤ (r+1)^(k+1)*base := by
          rw [pow_succ,mul_assoc]
          exact Nat.mul_le_mul_left _ cost
        rcases ih (z := w) (by omega) with ⟨l,hl,drop⟩ | ⟨a,ha,avoid⟩
        · exact Or.inl ⟨l,hl.trans room,drop⟩
        · exact Or.inr ⟨a,ha.trans room,avoid⟩
    · refine Or.inr ⟨z,le_trans ?_ enough,disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hit)⟩
      exact le_trans (by unfold base; omega : z.length ≤ base)
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem from_hit (hs : Sync M) (sc : Strong α Q M) (pos : 0 < r)
    (big : r < (states M v).card) (small : B.card ≤ k)
    (hit : CernyArea.Hit M ((r+1)^k*(v.length+Fintype.card Q)) B) :
    ∃ l : List α, l.length ≤ (r+1)^k*(v.length+Fintype.card Q) ∧
      (states M (v++l)).card + r ≤ (states M v).card := by
  rcases trade hs sc pos big (z := []) ((card_le_card inter_subset_right).trans small) with
    a | ⟨w,len,avoid⟩
  · exact a
  · obtain ⟨p,hp,hb⟩ := hit w len
    exact (disjoint_left.mp avoid hp hb).elim

end CernyFootprint
