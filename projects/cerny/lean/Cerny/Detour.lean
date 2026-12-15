module

public import Cerny.Four

/-!
# Example where every shortest reset word takes a step advancing no pair's shortest merge

For this 5-state automaton, the reset threshold is 12.
Every reset word of length 12 must apply B to the image {1,2,3}.
Under this step, the pair merging distances change from 4, 3, 6 to 5, 3, 7, respectively.
Requiring every step to decrease the merging distance of some pair raises the minimum length to 13.
-/

@[expose] public section

namespace CernyDetour

open CernyFour (A B Sync stepSet)
open Finset

abbrev Q := Fin 5

def M : DFA Bool Q where
  step q a := if a then (![2,1,4,3,2] : Q → Q) q else (![4,3,1,0,2] : Q → Q) q
  start := 0
  accept := ∅

def word := [B,A,A,B,B,A,A,B,A,A,A,B]
def restrictedWord := [B,A,A,B,A,A,A,B,A,A,A,A,B]

/-- Table of pair merging distances, verified by distance. -/
def d : Q → Q → ℕ :=
  ![![0,5,6,2,1], ![5,0,4,3,5], ![6,4,0,6,5], ![2,3,6,0,7], ![1,5,5,7,0]]

private theorem pair_step :
    (∀ p q, d p q = 0 ↔ p = q) ∧
    (∀ p q a, d p q ≤ d (M.step p a) (M.step q a) + 1) ∧
    (∀ p q, p ≠ q → ∃ a, d p q = d (M.step p a) (M.step q a) + 1) := by decide

/-- The two states can be merged by a word of the tabulated length and by no shorter word. -/
theorem distance (p q : Q) :
    (∃ w, w.length = d p q ∧ M.evalFrom p w = M.evalFrom q w) ∧
    (∀ w, M.evalFrom p w = M.evalFrom q w → d p q ≤ w.length) := by
  constructor
  · induction h : d p q generalizing p q with
    | zero =>
      exact ⟨[], rfl, (pair_step.1 p q).mp h⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := pair_step.2.2 p q (fun e => by
        have := (pair_step.1 p q).mpr e
        omega)
      obtain ⟨w, hw, merge⟩ := ih (M.step p a) (M.step q a) (by omega)
      exact ⟨a :: w, by rw [List.length_cons, hw], merge⟩
  · intro w
    induction w generalizing p q with
    | nil => exact fun h => ((pair_step.1 p q).mpr h).le
    | cons a w ih =>
      intro h
      exact (pair_step.2.1 p q a).trans (Nat.succ_le_succ (ih (M.step p a) (M.step q a) h))

/-- Some pair of distinct states in the current image S has its merging distance reduced by 1 in this step. -/
def Progress (S : Finset Q) (a : Bool) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ d p q = d (M.step p a) (M.step q a) + 1

def Directed : Finset Q → List Bool → Prop
  | _, [] => True
  | S, a :: w => Progress S a ∧ Directed (stepSet M a S) w

/-- There is a position where B is applied to the image {1,2,3}. -/
def UsesDetour : Finset Q → List Bool → Prop
  | _, [] => False
  | S, a :: w => (S = {1,2,3} ∧ a = B) ∨ UsesDetour (stepSet M a S) w

theorem detour :
    stepSet M B {1,2,3} = {1,3,4} ∧ ¬ Progress {1,2,3} B := by
  unfold Progress
  decide

theorem avoids {S : Finset Q} {w : List Bool} (h : Directed S w) :
    ¬ UsesDetour S w := by
  induction w generalizing S with
  | nil => exact id
  | cons a w ih =>
    rintro (⟨rfl,rfl⟩ | used)
    · exact detour.2 h.1
    · exact ih h.2 used

private structure Row where
  points : Finset Q
  bound : ℕ
  avoiding : ℕ
  afterA : Fin 31
  afterB : Fin 31

/-- Records two lower bounds and the row indices of the images under A and B.
The second lower bound forbids only applying B to {1,2,3}. -/
private def row : Fin 31 → Row :=
  ![⟨{0}, 0, 0, 4, 2⟩,
    ⟨{1}, 0, 0, 3, 1⟩,
    ⟨{2}, 0, 0, 1, 4⟩,
    ⟨{3}, 0, 0, 0, 3⟩,
    ⟨{4}, 0, 0, 2, 2⟩,
    ⟨{0,4}, 1, 1, 12, 2⟩,
    ⟨{0,3}, 2, 2, 5, 14⟩,
    ⟨{1,3}, 3, 3, 6, 7⟩,
    ⟨{1,2}, 4, 4, 7, 10⟩,
    ⟨{0,1}, 5, 5, 17, 8⟩,
    ⟨{1,4}, 5, 5, 14, 8⟩,
    ⟨{0,1,4}, 5, 5, 23, 8⟩,
    ⟨{2,4}, 5, 5, 8, 12⟩,
    ⟨{0,2}, 6, 6, 10, 12⟩,
    ⟨{2,3}, 6, 6, 9, 17⟩,
    ⟨{0,2,3}, 6, 6, 11, 23⟩,
    ⟨{0,2,4}, 6, 6, 24, 12⟩,
    ⟨{3,4}, 7, 7, 13, 14⟩,
    ⟨{0,3,4}, 7, 7, 16, 14⟩,
    ⟨{1,3,4}, 7, 7, 15, 22⟩,
    ⟨{0,1,2}, 8, 8, 19, 24⟩,
    ⟨{0,1,3}, 8, 8, 18, 22⟩,
    ⟨{1,2,3}, 8, 9, 21, 19⟩,
    ⟨{2,3,4}, 9, 9, 20, 23⟩,
    ⟨{1,2,4}, 9, 10, 22, 24⟩,
    ⟨{0,1,3,4}, 9, 10, 26, 22⟩,
    ⟨{0,2,3,4}, 10, 10, 28, 23⟩,
    ⟨{0,1,2,3}, 10, 11, 25, 29⟩,
    ⟨{0,1,2,4}, 10, 11, 29, 24⟩,
    ⟨{1,2,3,4}, 11, 12, 27, 29⟩,
    ⟨{0,1,2,3,4}, 12, 13, 30, 29⟩]

private def nextRow (i : Fin 31) (a : Bool) := if a then (row i).afterB else (row i).afterA

set_option maxRecDepth 4096 in
private theorem transition : ∀ i a,
    stepSet M a (row i).points = (row (nextRow i a)).points ∧
    (row i).bound ≤ (row (nextRow i a)).bound + 1 ∧
    ((row i).avoiding ≤ (row (nextRow i a)).avoiding + 1 ∨
      ((row i).points = {1,2,3} ∧ a = B)) := by decide

set_option maxRecDepth 4096 in
private theorem terminal : ∀ i (p : Q), (row i).points ⊆ {p} →
    (row i).bound = 0 ∧ (row i).avoiding = 0 := by decide

private theorem lower (w : List Bool) (p : Q) (i : Fin 31)
    (h : ∀ q ∈ (row i).points, M.evalFrom q w = p) :
    (row i).bound ≤ w.length ∧ ((row i).avoiding ≤ w.length ∨ UsesDetour (row i).points w) := by
  induction w generalizing i with
  | nil =>
    obtain ⟨u, v⟩ := terminal i p fun q hq => mem_singleton.mpr (h q hq)
    exact ⟨u.le, Or.inl v.le⟩
  | cons a w ih =>
    obtain ⟨step, bound, avoiding⟩ := transition i a
    have next : ∀ q ∈ (row (nextRow i a)).points, M.evalFrom q w = p := by
      rw [← step]
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      exact h x hx
    obtain ⟨base, alt⟩ := ih (nextRow i a) next
    refine ⟨bound.trans (Nat.succ_le_succ base), ?_⟩
    rw [UsesDetour, step]
    rcases avoiding with good | forced
    · rcases alt with short | used
      · exact Or.inl (good.trans (Nat.succ_le_succ short))
      · exact Or.inr (Or.inr used)
    · exact Or.inr (Or.inl forced)

private theorem initial : (row 30).points = univ := by decide

theorem bounds {w : List Bool} (h : Sync M w) :
    12 ≤ w.length ∧ (13 ≤ w.length ∨ UsesDetour univ w) := by
  obtain ⟨p, hp⟩ := h
  have b := lower w p 30 (fun q _ => hp q)
  rw [initial] at b
  exact b

/-- Every reset word of length 12 uses this transition. -/
theorem necessary {w : List Bool} (h : Sync M w) (hw : w.length = 12) :
    UsesDetour univ w :=
  (bounds h).2.resolve_left (by omega)

theorem shortest : word.length = 12 ∧ Sync M word ∧ ∀ w, Sync M w → 12 ≤ w.length :=
  ⟨rfl, ⟨2, by decide⟩, fun _ h => (bounds h).1⟩

set_option maxRecDepth 4096 in
theorem directed_word : Directed univ restrictedWord := by
  simp only [restrictedWord, Directed, Progress]
  repeat' apply And.intro
  all_goals decide

theorem shortest_directed :
    restrictedWord.length = 13 ∧ Sync M restrictedWord ∧ Directed univ restrictedWord ∧
      ∀ w, Sync M w → Directed univ w → 13 ≤ w.length :=
  ⟨rfl, ⟨2, by decide⟩, directed_word, fun _ h g => (bounds h).2.resolve_right (avoids g)⟩

end CernyDetour
