module

public import Cerny.Mass
public import Cerny.Canonical
public import Cerny.Four
import Mathlib.Tactic.FinCases

/-!
# A 5-state synchronizing example that cannot preserve non-decreasing weight

Let A = 43032 and B = 13023. There are two positive integer weight functions that simultaneously minimize
the total deficit for each letter. Under either weight, expanding preimages from a singleton to the whole set requires a decreasing step.
-/

@[expose] public section

namespace CernyMassExamples

open CernyMass
open CernyFour (A B Sync stepSet)

abbrev Q := Fin 5

def M : DFA Bool Q where
  step x a := if a then (![1,3,0,2,3] : Q → Q) x else (![4,3,0,3,2] : Q → Q) x
  start := 0
  accept := ∅

def p : Q → ℕ := ![1,1,1,2,1]

theorem connected : Connected M := by
  let toZero : Q → List Bool := ![[], [A,B,A], [A], [B,A], [A,A]]
  let fromZero : Q → List Bool := ![[], [B], [A,A], [B,A], [A]]
  have h : ∀ x, M.evalFrom x (toZero x) = 0 := by decide
  have g : ∀ y, M.evalFrom 0 (fromZero y) = y := by decide
  intro x y
  exact ⟨toZero x ++ fromZero y, by rw [DFA.evalFrom_of_append, h, g]⟩

theorem hole : HasHole M := ⟨A, 1, by decide⟩

theorem p_good : Good M p := by unfold Good; decide

theorem good_iff (q : Q → ℕ) : Good M q ↔ q = (fun _ => 1) ∨ q = p := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h.2 A 1
    have h4 := h.2 B 4
    have h2 := h.2 A 2
    have h0 := h.2 A 0
    have h3 := h.2 B 3
    rw [incoming, show fiber (transition M A) 1 = ∅ by decide, Finset.sum_empty] at h1
    rw [incoming, show fiber (transition M B) 4 = ∅ by decide, Finset.sum_empty] at h4
    rw [incoming, show fiber (transition M A) 2 = {4} by decide, Finset.sum_singleton] at h2
    rw [incoming, show fiber (transition M A) 0 = {2} by decide, Finset.sum_singleton] at h0
    rw [incoming, show fiber (transition M B) 3 = {1,4} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at h3
    have e0 : q 0 = 1 := by have := h.1 0; omega
    have e1 : q 1 = 1 := by have := h.1 1; omega
    have e2 : q 2 = 1 := by have := h.1 2; omega
    have e4 : q 4 = 1 := by have := h.1 4; omega
    have e3 : q 3 = 1 ∨ q 3 = 2 := by have := h.1 3; omega
    rcases e3 with e3 | e3
    · left; funext x; fin_cases x <;> simp [e0, e1, e2, e3, e4]
    · right; funext x; fin_cases x <;> simp [p, e0, e1, e2, e3, e4]
  · rintro (rfl | rfl)
    · exact good_one M
    · exact p_good

theorem canonical_eq : canonical M = p := by
  rcases (good_iff _).mp (canonical_good M) with h | h
  · have he := canonical_greatest connected hole p_good 3
    rw [h] at he
    exact False.elim ((by decide : ¬ p 3 ≤ 1) he)
  · exact h

/-- All initial states mapped to y by the word w. -/
def target (y : Q) (w : List Bool) : Finset Q :=
  Finset.univ.filter fun x => M.evalFrom x w = y

def back (a : Bool) (S : Finset Q) : Finset Q :=
  Finset.univ.filter fun x => M.step x a ∈ S

def mass (q : Q → ℕ) (S : Finset Q) := ∑ x ∈ S, q x

/-- The weight of the preimage never decreases as the word is extended from the right. -/
def Nondecreasing (q : Q → ℕ) (y : Q) : List Bool → Prop
  | [] => True
  | a :: w => Nondecreasing q y w ∧ mass q (target y w) ≤ mass q (target y (a :: w))

def safe : Fin 8 → Finset Q :=
  ![{0}, {1}, {2}, {3}, {4}, {1,3}, {1,4}, {0,1,4}]

theorem closed {q : Q → ℕ} (h : Good M q) :
    ∀ i a, mass q (safe i) ≤ mass q (back a (safe i)) → ∃ j, back a (safe i) = safe j := by
  rcases (good_iff q).mp h with rfl | rfl <;> decide

theorem stays {q : Q → ℕ} (h : Good M q) (y : Q) (w : List Bool)
    (hn : Nondecreasing q y w) : ∃ i, target y w = safe i := by
  induction w with
  | nil => exact (by decide : ∀ z, ∃ i, target z [] = safe i) y
  | cons a w ih =>
    obtain ⟨i, hi⟩ := ih hn.1
    have he : target y (a :: w) = back a (target y w) := by
      unfold target back
      apply Finset.filter_congr
      intro x _
      rw [Finset.mem_filter, DFA.evalFrom_cons]
      exact ⟨fun e => ⟨Finset.mem_univ _, e⟩, And.right⟩
    have hle := hn.2
    rw [he, hi] at hle ⊢
    exact closed h i a hle

theorem must_drop {q : Q → ℕ} (h : Good M q) (y : Q) (w : List Bool)
    (hw : ∀ x, M.evalFrom x w = y) : ¬ Nondecreasing q y w := by
  intro hn
  obtain ⟨i, hi⟩ := stays h y w hn
  have hall : target y w = Finset.univ := by ext x; simp [target, hw]
  exact (by decide : ∀ j, safe j ≠ Finset.univ) i (hi.symm.trans hall)

/-- Lower bound on the number of steps required to merge a subset of each row. -/
def rows : Fin 14 → Finset Q × ℕ :=
  ![({1,3},1), ({0,1},2), ({0,4},2), ({0,2},3), ({2,3},4), ({2,4},4),
    ({3,4},5), ({0,3},6), ({1,2},7), ({0,2,3},8), ({0,3,4},8),
    ({0,1,2,3},9), ({2,3,4},9), ({0,2,3,4},10)]

set_option maxRecDepth 4096 in
theorem row_step : ∀ i a, 1 < (rows i).2 → ∃ j,
    (rows i).2 ≤ (rows j).2 + 1 ∧ (rows j).1 ⊆ stepSet M a (rows i).1 := by decide

theorem lower (w : List Bool) (y : Q) (i : Fin 14)
    (hw : ∀ x ∈ (rows i).1, M.evalFrom x w = y) : (rows i).2 ≤ w.length := by
  induction w generalizing i with
  | nil =>
    have hn : ∀ j (z : Q), ¬ (rows j).1 ⊆ {z} := by decide
    exact False.elim (hn i y fun x hx => Finset.mem_singleton.mpr (hw x hx))
  | cons a w ih =>
    rw [List.length_cons]
    by_cases h : 1 < (rows i).2
    · obtain ⟨j, hlen, hj⟩ := row_step i a h
      refine hlen.trans (Nat.succ_le_succ (ih j ?_))
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hj hx)
      exact hw u hu
    · omega

def word := [B,A,B,A,A,A,B,A,B,A]

theorem shortest : word.length = 10 ∧ Sync M word ∧ ∀ w, Sync M w → 10 ≤ w.length := by
  refine ⟨rfl, ⟨3, by decide⟩, ?_⟩
  rintro w ⟨y, hw⟩
  exact lower w y 13 (fun x _ => hw x)

/-- If synchronization is possible without decreasing preimage weight, the sum of deficits of the two letters is at least 3. -/
theorem cost_lower {q : Q → ℕ} (hp : ∀ x, 0 < q x) (y : Q) (w : List Bool)
    (hw : ∀ x, M.evalFrom x w = y) (hn : Nondecreasing q y w) :
    3 ≤ deficit q (transition M A) + deficit q (transition M B) := by
  have ha : holes (transition M A) = 1 := by decide
  have hb : holes (transition M B) = 1 := by decide
  have la : holes (transition M A) ≤ deficit q (transition M A) := missed_le_deficit hp _
  have lb : holes (transition M B) ≤ deficit q (transition M B) := missed_le_deficit hp _
  by_contra! h
  have hg : Good M q := by
    apply (good_iff_minimal hp).mpr
    intro a
    cases a
    · exact (show deficit q (transition M A) = holes (transition M A) by omega)
    · exact (show deficit q (transition M B) = holes (transition M B) by omega)
  exact must_drop hg y w hw hn

/-- Increasing only the weight of state 2 allows a shortest word to achieve the deficit lower bound. -/
def pPlus : Q → ℕ := ![1,1,2,2,1]

theorem one_extra :
    (∀ x, 0 < pPlus x) ∧ deficit pPlus (transition M A) = 2 ∧
    deficit pPlus (transition M B) = 1 ∧
    (∀ x, M.evalFrom x word = 3) ∧ Nondecreasing pPlus 3 word := by
  simp only [word, Nondecreasing]
  decide

end CernyMassExamples
