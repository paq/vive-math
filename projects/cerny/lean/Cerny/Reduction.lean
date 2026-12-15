module

public import Cerny.Ranks

/-!
# Reduction from Strongly Connected to General Synchronizing Automata

The states reachable from a reset target z are closed under transitions. Since every state
can return to z, this subautomaton is strongly connected. Append short words to drive all
states into the subautomaton, then read a reset word for it; if the subautomaton is small,
a crude cubic upper bound suffices.
-/

@[expose] public section

namespace CernyReduction

open Finset CernyReturn CernyRanks
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} (M : DFA α Q) (z : Q)

/-- States reachable from z. -/
abbrev Component := {q : Q // ∃ w : List α, M.evalFrom z w = q}

theorem closed {q : Q} (h : ∃ w : List α, M.evalFrom z w = q) (u : List α) :
    ∃ w : List α, M.evalFrom z w = M.evalFrom q u := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w ++ u, M.evalFrom_of_append _ _ _⟩

def component : DFA α (Component M z) where
  step q a := ⟨M.step q.val a, closed M z q.property [a]⟩
  start := ⟨z, [], rfl⟩
  accept := {q | q.val ∈ M.accept}

theorem eval_component (q : Component M z) (u : List α) :
    ((component M z).evalFrom q u).val = M.evalFrom q.val u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih ((component M z).step q a)

variable {z} {w : List α}

theorem sync_component (reset : ∀ q, M.evalFrom q w = z) : Sync (component M z) := by
  refine ⟨w, ⟨z,[],rfl⟩, fun q => Subtype.ext ?_⟩
  exact (eval_component M z q w).trans (reset q.val)

theorem strong_component (reset : ∀ q, M.evalFrom q w = z) :
    ∀ x y, ∃ u, (component M z).evalFrom x u = y := by
  intro x y
  obtain ⟨u, hu⟩ := y.property
  refine ⟨w ++ u, Subtype.ext ?_⟩
  rw [eval_component, DFA.evalFrom_of_append, reset, hu]

variable [Fintype Q]

/-- Any single state can reach the reset target in fewer than n letters. -/
theorem short_to_reset (reset : ∀ q, M.evalFrom q w = z) (x : Q) :
    ∃ u : List α, u.length < Fintype.card Q ∧ M.evalFrom x u = z := by
  obtain ⟨u,hu,hit⟩ := short_detect M {x} id (fun y => if y = z then 1 else 0)
    ⟨w, by simp [reset]⟩
  exact ⟨u,hu,by simpa using hit⟩

/-- States already inside the subautomaton remain in it after reading any further word. -/
theorem enter (reset : ∀ q, M.evalFrom q w = z) (S : Finset Q) :
    ∃ u : List α, u.length ≤ S.card * Fintype.card Q ∧
      ∀ x ∈ S, ∃ v : List α, M.evalFrom z v = M.evalFrom x u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨u,hu,hit⟩ := ih
    obtain ⟨v,hv,eq⟩ := short_to_reset M reset (M.evalFrom x u)
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hx, Nat.succ_mul]
      omega
    · intro y hy
      rw [DFA.evalFrom_of_append]
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨[],eq.symm⟩
      · exact closed M z (hit y hy) v

/-- Using at most n² letters per rank drop, compress to at most 1 state in at most k steps. -/
theorem compress (hsync : Sync M) (S : Finset Q) (k : ℕ) (hk : S.card ≤ k+1) :
    ∃ u : List α, u.length ≤ k * Fintype.card Q ^ 2 ∧ (run M S u).card ≤ 1 := by
  induction k generalizing S with
  | zero => exact ⟨[], by simp, by simpa [run] using hk⟩
  | succ k ih =>
    by_cases hs : 1 < S.card
    · obtain ⟨u,hu,smaller⟩ := CernyRanks.drop M hsync S hs
      obtain ⟨v,hv,last⟩ := ih (run M S u) (by omega)
      refine ⟨u ++ v, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · rw [run_append]
        exact last
    · exact ⟨[], by simp, by simpa [run] using le_of_not_gt hs⟩

/-- Cubic upper bound on reset word length used when the subautomaton is small. -/
theorem cubic (hsync : Sync M) :
    ∃ u : List α, u.length ≤ Fintype.card Q ^ 3 ∧ ∃ q, ∀ x, M.evalFrom x u = q := by
  obtain ⟨u,hu,one⟩ := compress M hsync univ (Fintype.card Q) (by simp)
  refine ⟨u, ?_, M.evalFrom M.start u, fun x => ?_⟩
  · rw [show Fintype.card Q ^ 3 = Fintype.card Q * Fintype.card Q ^ 2 by ring]
    exact hu
  · exact card_le_one_iff.mp one (mem_image_of_mem _ (mem_univ x))
      (mem_image_of_mem _ (mem_univ M.start))

/-- Converts a cost whose J-fold multiple is at most n³ into a rational inequality. -/
theorem one_over {J a n : ℕ} (hj : 0 < J) (ha : J*a ≤ n^3) :
    (a : ℚ) ≤ 1/(J : ℚ) * (n : ℚ)^3 := by
  have hp : 0 < (J : ℚ) := by exact_mod_cast hj
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
  exact_mod_cast ha

/-- When the subautomaton size m is smaller than N, we have Jm ≤ n,
so its cubic bound m³ fits within n³/J of the total budget. -/
theorem small_cost_for {β : ℚ} (hβ : 0 ≤ β) {J m n a : ℕ} (hj : 0 < J) (hm : m ≤ n) (h : J*m ≤ n) (ha : a ≤ m^3) :
    (a : ℚ) ≤ (β + 20/(J : ℚ)) * (n : ℚ)^3 := by
  have cost : J*a ≤ n^3 := by
    nlinarith only [Nat.mul_le_mul_left J ha, Nat.mul_le_mul h (Nat.pow_le_pow_left hm 2)]
  apply (one_over hj cost).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : 0 < (J : ℚ) := by exact_mod_cast hj
  have hle : 1/(J : ℚ) ≤ 20/(J : ℚ) := div_le_div_of_nonneg_right (by norm_num) hp.le
  linarith

/-- Transfers an upper bound for strongly connected automata to arbitrary synchronizing automata
at an additional initial entry cost of n³/J; the subautomaton state type stays in the same universe as Q. -/
theorem reduce_with {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q)
    (hsync : Sync M) (β : ℚ) (hβ : 0 ≤ β) (N J : ℕ) (hj : 0 < J)
    (hn : J*N ≤ Fintype.card Q) (hn' : J ≤ Fintype.card Q)
    (scbound : ∀ (X : Type v) [Fintype X] (A : DFA α X),
      Sync A → (∀ x y, ∃ w, A.evalFrom x w = y) → N ≤ Fintype.card X →
        ∃ w : List α, (w.length : ℚ) ≤ (β + 20/(J : ℚ)) * (Fintype.card X : ℚ)^3 ∧
          ∃ q, ∀ x, A.evalFrom x w = q) :
    ∃ w : List α, (w.length : ℚ) ≤ (β + 21/(J : ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨w,z,reset⟩ := hsync
  have sub : Fintype.card (Component M z) ≤ Fintype.card Q :=
    Fintype.card_le_of_injective (fun q : Component M z => q.val) Subtype.val_injective
  have sync := sync_component M reset
  have core : ∃ b : List α,
      (b.length : ℚ) ≤ (β + 20/(J : ℚ)) * (Fintype.card Q : ℚ)^3 ∧
        ∃ r, ∀ y, (component M z).evalFrom y b = r := by
    by_cases hm : N ≤ Fintype.card (Component M z)
    · obtain ⟨b,hb,r,hr⟩ :=
        scbound (Component M z) (component M z) sync (strong_component M reset) hm
      refine ⟨b, hb.trans ?_, r, hr⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.pow_le_pow_left sub 3
    · obtain ⟨b,hb,r,hr⟩ := cubic (component M z) sync
      have size : J * Fintype.card (Component M z) ≤ Fintype.card Q :=
        (Nat.mul_le_mul_left J (show Fintype.card (Component M z) ≤ N by omega)).trans hn
      exact ⟨b, small_cost_for hβ hj sub size hb, r, hr⟩
  obtain ⟨b,hb,r,hr⟩ := core
  obtain ⟨u,hu,hit⟩ := enter M reset univ
  rw [card_univ] at hu
  have cost : J * u.length ≤ Fintype.card Q ^ 3 := by
    nlinarith only [Nat.mul_le_mul hn' hu]
  refine ⟨u ++ b, ?_, r.val, ?_⟩
  · rw [List.length_append, Nat.cast_add]
    have split : β + 21/(J : ℚ) = 1/J + (β + 20/J) := by ring
    rw [split, add_mul]
    exact add_le_add (one_over hj cost) hb
  · intro x
    let y : Component M z := ⟨M.evalFrom x u, hit x (mem_univ _)⟩
    rw [DFA.evalFrom_of_append]
    exact (eval_component M z y b).symm.trans (congrArg Subtype.val (hr y))

theorem small_cost {J m n a : ℕ} (hj : 0 < J) (hm : m ≤ n) (h : J*m ≤ n) (ha : a ≤ m^3) :
    (a : ℚ) ≤ (749/5832 + 20/(J : ℚ)) * (n : ℚ)^3 :=
  small_cost_for (β := 749/5832) (by norm_num) hj hm h ha

theorem reduce {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q)
    (hsync : Sync M) (N J : ℕ) (hj : 0 < J)
    (hn : J*N ≤ Fintype.card Q) (hn' : J ≤ Fintype.card Q)
    (scbound : ∀ (X : Type v) [Fintype X] (A : DFA α X),
      Sync A → (∀ x y, ∃ w, A.evalFrom x w = y) → N ≤ Fintype.card X →
        ∃ w : List α, (w.length : ℚ) ≤ (749/5832 + 20/(J : ℚ)) * (Fintype.card X : ℚ)^3 ∧
          ∃ q, ∀ x, A.evalFrom x w = q) :
    ∃ w : List α, (w.length : ℚ) ≤ (749/5832 + 21/(J : ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q :=
  reduce_with M hsync (749/5832) (by norm_num) N J hj hn hn' scbound

end CernyReduction
