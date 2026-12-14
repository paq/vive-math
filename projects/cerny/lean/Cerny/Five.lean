module

public import Cerny.Four

/-! # Reset Words for 5-State Automata

Attach the chain {0,2} → 3 → 4 → 0 to the cycle 0 → 1 → 2 → 0.
The lower bound proof allows multiple subsets at the same step count.
-/

@[expose] public section

namespace CernyFive

open CernyFour (A B Sync stepSet)

abbrev Q := Fin 5

def M : DFA Bool Q where
  step q c := if c then (![3,1,3,4,0] : Q → Q) q else (![1,2,0,3,4] : Q → Q) q
  start := 0
  accept := ∅

def word := [B,A,A,B,A,B,A,A,B,A,B,B,A,A,B]

structure Row where
  points : Finset Q
  bound : ℕ
  afterA : Fin 22
  afterB : Fin 22

/-- The last 2 columns record row indices of subsets contained in each letter's image; row 0 is the empty set. -/
def row : Fin 22 → Row :=
  ![⟨∅, 0, 0, 0⟩,         ⟨{0,2}, 1, 3, 0⟩,     ⟨{1,2}, 2, 1, 5⟩,
    ⟨{0,1}, 3, 2, 5⟩,     ⟨{1,4}, 4, 8, 3⟩,     ⟨{1,3}, 5, 10, 4⟩,
    ⟨{0,4}, 5, 4, 7⟩,     ⟨{0,3}, 6, 5, 9⟩,     ⟨{2,4}, 6, 6, 7⟩,
    ⟨{3,4}, 6, 9, 6⟩,     ⟨{2,3}, 7, 7, 9⟩,     ⟨{0,2,4}, 7, 15, 7⟩,
    ⟨{1,2,3}, 8, 10, 16⟩, ⟨{1,2,4}, 8, 11, 14⟩, ⟨{0,1,3}, 9, 12, 16⟩,
    ⟨{0,1,4}, 9, 13, 14⟩, ⟨{1,3,4}, 10, 18, 15⟩, ⟨{0,3,4}, 11, 16, 17⟩,
    ⟨{2,3,4}, 12, 17, 17⟩, ⟨{1,2,3,4}, 13, 18, 20⟩, ⟨{0,1,3,4}, 14, 19, 20⟩,
    ⟨{0,1,2,3,4}, 15, 21, 20⟩]

def nextRow (i : Fin 22) (a : Bool) := if a then (row i).afterB else (row i).afterA

set_option maxRecDepth 4096 in
theorem transition : ∀ i a, (row i).bound ≤ (row (nextRow i a)).bound + 1 ∧
    (row (nextRow i a)).points ⊆ stepSet M a (row i).points := by decide

set_option maxRecDepth 4096 in
theorem terminal : ∀ i (p : Q), (row i).points ⊆ {p} → (row i).bound = 0 := by decide

theorem lower (w : List Bool) (p : Q) (i : Fin 22)
    (h : ∀ q ∈ (row i).points, M.evalFrom q w = p) : (row i).bound ≤ w.length := by
  induction w generalizing i with
  | nil =>
    exact (terminal i p fun q hq => Finset.mem_singleton.mpr (h q hq)).le
  | cons a w ih =>
    obtain ⟨hlen, hsub⟩ := transition i a
    refine hlen.trans (Nat.succ_le_succ (ih (nextRow i a) ?_))
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hq)
    exact h x hx

theorem shortest : word.length = 15 ∧ Sync M word ∧ ∀ w, Sync M w → 15 ≤ w.length := by
  refine ⟨rfl, ⟨3, by decide⟩, ?_⟩
  rintro w ⟨p, hp⟩
  exact lower w p 21 (fun q _ => hp q)

end CernyFive
