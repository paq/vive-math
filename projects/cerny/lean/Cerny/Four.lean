module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card

/-!
# Reset Words for 4-State Automata

Read A and B from left to right; both examples share a common lower bound proof.
In Cerny/Counterexamples.lean, A corresponds to false and B to true.
-/

@[expose] public section

namespace CernyFour

variable {σ : Type} [DecidableEq σ] {k : ℕ}

def Sync (M : DFA Bool σ) (w : List Bool) : Prop :=
  ∃ p, ∀ q, M.evalFrom q w = p

def stepSet (M : DFA Bool σ) (a : Bool) (S : Finset σ) : Finset σ :=
  S.image (fun q => M.step q a)

/-- Mark the set R i; after 1 step, at least mark i − 1 remains. -/
def Certificate (M : DFA Bool σ) (R : Fin k → Finset σ) : Prop :=
  (∀ i, 2 ≤ (R i).card) ∧
  ∀ i, 0 < i.val → ∀ a, ∃ j, i.val ≤ j.val + 1 ∧ R j ⊆ stepSet M a (R i)

theorem need_steps {M : DFA Bool σ} {R : Fin k → Finset σ}
    (h : Certificate M R) (i : Fin k) (w : List Bool) (p : σ)
    (hw : ∀ q ∈ R i, M.evalFrom q w = p) :
    i.val + 1 ≤ w.length := by
  induction w generalizing i with
  | nil =>
    have hsub : R i ⊆ {p} := by
      intro q hq
      exact Finset.mem_singleton.mpr (hw q hq)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    exact False.elim ((by decide : ¬ (2 ≤ 1)) ((h.1 i).trans hcard))
  | cons a w ih =>
    rw [List.length_cons]
    by_cases hi : 0 < i.val
    · obtain ⟨j, hij, hsub⟩ := h.2 i hi a
      have hj : ∀ q ∈ R j, M.evalFrom q w = p := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hq)
        exact hw x hx
      exact Nat.succ_le_succ (hij.trans (ih j hj))
    · omega

abbrev Q := Fin 4
abbrev A := false
abbrev B := true

def machine (a b : Q → Q) : DFA Bool Q where
  step q c := if c then b q else a q
  start := 0
  accept := ∅

def A₁ : Q → Q := ![1, 2, 3, 0]
def B₁ : Q → Q := ![0, 1, 2, 0]
def A₂ : Q → Q := ![1, 3, 2, 0]
def B₂ : Q → Q := ![2, 1, 0, 2]

def M₁ := machine A₁ B₁
def M₂ := machine A₂ B₂

theorem twice : B₂ ∘ B₂ = B₁ := by funext x; revert x; decide

/-- Map local state indices to the cpr4 numbering in hhmm-umr/cerny-conjecture-lean. -/
def rename : Q → Q := ![1, 2, 0, 3]

theorem cpr4_transitions :
    (∀ x y, rename x = rename y → x = y) ∧
    (∀ y, ∃ x, rename x = y) ∧
    (∀ x, rename (A₂ x) = (![0, 2, 3, 1] : Q → Q) (rename x)) ∧
    (∀ x, rename (B₂ x) = (![1, 0, 2, 0] : Q → Q) (rename x)) := by decide

def R₁ : Fin 9 → Finset Q :=
  ![{0,3}, {2,3}, {1,2}, {0,1}, {1,3}, {0,2}, {1,2,3}, {0,1,2}, {0,1,2,3}]

def R₂ : Fin 9 → Finset Q :=
  ![{0,3}, {1,3}, {0,1}, {1,2}, {0,2}, {2,3}, {1,2,3}, {0,1,2}, {0,1,2,3}]

set_option maxRecDepth 4096 in
theorem check₁ : Certificate M₁ R₁ := by unfold Certificate; decide

set_option maxRecDepth 4096 in
theorem check₂ : Certificate M₂ R₂ := by unfold Certificate; decide

theorem shortest₁ :
    Sync M₁ [B,A,A,A,B,A,A,A,B] ∧ ∀ w, Sync M₁ w → 9 ≤ w.length := by
  constructor
  · exact ⟨0, by decide⟩
  · rintro w ⟨p, hp⟩
    exact need_steps check₁ 8 w p (fun q _ => hp q)

theorem shortest₂ :
    Sync M₂ [B,A,A,B,A,B,A,A,B] ∧ ∀ w, Sync M₂ w → 9 ≤ w.length := by
  constructor
  · exact ⟨2, by decide⟩
  · rintro w ⟨p, hp⟩
    exact need_steps check₂ 8 w p (fun q _ => hp q)

end CernyFour
