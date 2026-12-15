module

public import Cerny.Ranks

/-!
# Intervals with small changes in rank and degree

Increase the length bound geometrically and choose an interval where the minimum rank drops little.
Inspect the merge graph on the image X of the chosen word, and then select one of the
equally spaced intervals where the maximum degree increases little.
-/

@[expose] public section

namespace CernyIntervals

open Finset CernyRanks CernyReturn CernyTransport CernyThreshold
open scoped Classical

theorem slow_step {P n : ℕ} (hP : 0 < P) (a : ℕ → ℕ) (bound : a P ≤ n) :
    ∃ i < P, a (i+1) ≤ a i + n / P := by
  by_contra! h
  have big (i : ℕ) (hi : i ≤ P) : i * (n / P + 1) ≤ a i := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      have := ih (by omega)
      have step := h j (by omega)
      omega
  exact (Nat.lt_mul_div_succ n hP).not_ge ((big P le_rfl).trans bound)

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
variable {A P J : ℕ}

/-- Once n is at least this threshold, all P candidate intervals together fit within n²/J. -/
def cutoff (A P J : ℕ) := J * P * (2*A+1)^(P+1)

structure Stable (v : List α) (A P J : ℕ) : Prop where
  bounded : J * (P * (A * (Fintype.card Q + v.length))) ≤ Fintype.card Q ^ 2
  rank : ∀ w : List α, w.length ≤ A * (Fintype.card Q + v.length) →
    (states M v).card ≤ (states M (v ++ w)).card + Fintype.card Q / P

/-- The interval search may start once the minimum rank up to length T has already been achieved. -/
theorem stable_from (hP : 0 < P) {T : ℕ} (ht : Fintype.card Q ≤ T)
    (hn : cutoff A P J * T ≤ Fintype.card Q ^ 2) :
    ∃ v : List α, Stable M v A P J ∧
      ∀ w : List α, w.length ≤ T → (states M v).card ≤ (states M w).card := by
  let n := Fintype.card Q
  let t (i : ℕ) := (2*A+1)^i * T
  choose word spec using fun i => minimum M (t i)
  let a (i : ℕ) := n - (states M (word i)).card
  obtain ⟨i,hi,slow⟩ := slow_step (n := n) hP a (Nat.sub_le _ _)
  have ord (j k : ℕ) (h : j ≤ k) : t j ≤ t k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
  have ti : T ≤ t i := by simpa [t] using ord 0 i (Nat.zero_le _)
  have ni : n ≤ t i := ht.trans ti
  have current := (spec i).short
  have base : t i + A * (n + (word i).length) ≤ t (i+1) := by
    have le := Nat.mul_le_mul_left A (Nat.add_le_add ni current)
    have h : t (i+1) = t i + A * (t i + t i) := by unfold t; rw [pow_succ]; ring
    omega
  refine ⟨word i, ⟨?_, ?_⟩, fun w hw => (spec i).low w (hw.trans ti)⟩
  · have up : A * (n + (word i).length) ≤ t (P+1) :=
      le_trans (Nat.le_trans (Nat.le_add_left _ _) base) (ord _ _ (by omega))
    calc
      J * (P * (A * (n + (word i).length))) ≤ J * (P * t (P+1)) :=
        Nat.mul_le_mul_left J (Nat.mul_le_mul_left P up)
      _ = cutoff A P J * T := by unfold cutoff t; ring
      _ ≤ n^2 := hn
  · intro w hw
    have hl := (spec (i+1)).low (word i ++ w) (by
      rw [List.length_append]
      exact (Nat.add_le_add current hw).trans base)
    have cap : (states M (word i)).card ≤ n := card_le_univ _
    unfold a at slow
    change (states M (word i)).card ≤ _ + n / P
    omega

theorem stable (hP : 0 < P) (hn : cutoff A P J ≤ Fintype.card Q) :
    ∃ v : List α, Stable M v A P J := by
  obtain ⟨v,st,_⟩ := stable_from M hP le_rfl (by rw [sq]; exact Nat.mul_le_mul_right _ hn)
  exact ⟨v, st⟩

variable [Fintype X] [DecidableEq X] {M} {ι : X → Q} {π : Q → X} {v : List α}

omit [DecidableEq X] in
theorem Stable.core_rank (st : Stable M v A P J) (p : Core M ι π v) (w : List α)
    (hw : w.length ≤ A * (Fintype.card Q + v.length)) :
    Fintype.card X ≤ (states M (v ++ w)).card + Fintype.card Q / P := by
  classical
  rw [p.card]
  exact st.rank _ hw

theorem transport (st : Stable M v A P J) (ha : 1 ≤ A) (p : Core M ι π v)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (t : ℕ) (x y : X) :
    (graph M ι t y).card ≤
      (graph M ι (t + (Fintype.card Q + v.length)) x).card + Fintype.card Q / P := by
  obtain ⟨a, rfl⟩ := one_step M ι π p.onto sc x y
  let f (z : X) := (machine M ι π).step z a
  have eq (z : X) : ι (f z) = M.evalFrom (ι z) (a.val ++ v) := by
    rw [DFA.evalFrom_of_append]
    exact p.factor _
  have length : (a.val ++ v).length ≤ Fintype.card Q + v.length := by
    rw [List.length_append]
    exact Nat.add_le_add_right a.property.le _
  refine degree _ (by omega) eq ?_ x
  exact (st.core_rank p _ (length.trans (Nat.le_mul_of_pos_left _ ha))).trans
    (Nat.add_le_add_right (rank_lift M ι v π p.factor _ f eq) _)

structure Calm (M : DFA α Q) (ι : X → Q) (v : List α) (A P L s t u d : ℕ) : Prop where
  start : s + v.length = t
  last : t + Fintype.card Q ≤ u
  width : (A-1) * (Fintype.card Q + v.length) + s = u
  inside : u ≤ L
  close : L ≤ s + P * (A * (Fintype.card Q + v.length))
  low : ∀ x, d ≤ (graph M ι s x).card
  high : ∀ x, (graph M ι u x).card ≤ d + 2 * (Fintype.card Q / P)

/-- Obtains a degree lower bound across the entire interval from the maximum degree
at one step earlier than the left endpoint. -/
theorem calm (st : Stable M v A P J) (hp : 0 < P) (ha : 2 ≤ A) (p : Core M ι π v)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) {L : ℕ}
    (hl : P * (A * (Fintype.card Q + v.length)) ≤ L) :
    ∃ s t u d, Calm M ι v A P L s t u d := by
  let n := Fintype.card Q
  let R := n + v.length
  let W := A * R
  let T (j : ℕ) := L - P * W + j * W
  choose y _ largest using fun i : ℕ => exists_max_image (univ : Finset X)
    (fun y => (graph M ι (T i) y).card) ⟨π M.start, mem_univ _⟩
  let a (i : ℕ) := (graph M ι (T i) (y i)).card
  have cap : a P ≤ n :=
    (card_le_univ _).trans (Fintype.card_le_of_surjective π p.onto)
  obtain ⟨i,hi,step⟩ := slow_step hp a cap
  let s := T i + R
  let d := a i - n/P
  have next : T (i+1) = T i + A * R := by
    simp only [T, W, Nat.succ_mul, Nat.add_assoc]
  have cut : A * R = (A-1)*R + R := by
    simpa [Nat.sub_add_cancel (show 1 ≤ A by omega)] using
      Nat.succ_mul (A-1) R
  have long := Nat.le_mul_of_pos_left R (show 0 < A-1 by omega)
  refine ⟨s, s + v.length, T (i+1), d, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s + v.length + n ≤ _
    unfold s
    change T i + (n + v.length) + v.length + n ≤ _
    unfold R at next cut long
    omega
  · change (A-1) * R + (T i + R) = _
    omega
  · have small : (i+1) * W ≤ P * W := Nat.mul_le_mul_right W hi
    have big : P * W ≤ L := hl
    unfold T
    omega
  · change L ≤ T i + R + P * W
    unfold T
    omega
  · intro x
    have le : a i ≤ (graph M ι s x).card + n / P :=
      transport st (by omega) p sc (T i) x (y i)
    exact Nat.sub_le_iff_le_add.mpr le
  · intro x
    have bound : (graph M ι (T (i+1)) x).card ≤ a (i+1) :=
      largest (i+1) _ (mem_univ x)
    change _ ≤ d + 2 * (n / P)
    unfold d
    omega

end CernyIntervals
