module

public import Cerny.SparseCore
public import Cerny.Reduction

/-!
# Reduction from Strongly Connected Automata to General Automata

Use the component reachable from a reset target of the automaton.
The cost of entering this component is always at most n².
-/

@[expose] public section

namespace CernyFixedReduction

open Finset CernyReturn CernyReduction CernyFixedDepth CernySparseCore
open scoped Classical

universe u v

def Strong (_α : Type u) (Q : Type v) [Fintype Q] (M : DFA _α Q) :=
  ∀ x y, ∃ w, M.evalFrom x w = y

def All (_α : Type u) (Q : Type v) [Fintype Q] (_M : DFA _α Q) := True

/-- Components with fewer than N states are handled by the uniform constant N³. -/
theorem lift {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q) (sync : Sync M)
    (N : ℕ) {δ : ℝ} (pos : 0 ≤ δ)
    (bound : ∀ (X : Type v) [Fintype X] (P : DFA α X), Sync P → Strong α X P →
      N ≤ Fintype.card X → ∃ w : List α, (w.length:ℝ) ≤ δ*(Fintype.card X:ℝ)^3 ∧
        ∃ z, ∀ x, P.evalFrom x w = z) :
    ∃ w : List α, (w.length:ℝ) ≤ δ*(Fintype.card Q:ℝ)^3+(Fintype.card Q:ℝ)^2+(N:ℝ)^3 ∧
      ∃ z, ∀ x, M.evalFrom x w = z := by
  obtain ⟨w,z,reset⟩ := sync
  let P := component M z
  let m := Fintype.card (Component M z)
  let n := Fintype.card Q
  have sub : m ≤ n := Fintype.card_le_of_injective _ Subtype.val_injective
  have hs := sync_component M reset
  have ex : ∃ u : List α, (u.length:ℝ) ≤ δ*(n:ℝ)^3+(N:ℝ)^3 ∧
      ∃ p, ∀ x, P.evalFrom x u = p := by
    by_cases big : N ≤ m
    · obtain ⟨u,hu,eq⟩ := bound _ P hs (strong_component M reset) big
      have pow : (m:ℝ)^3 ≤ (n:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left sub 3
      exact ⟨u,hu.trans ((mul_le_mul_of_nonneg_left pow pos).trans
        (le_add_of_nonneg_right (by positivity))),eq⟩
    · obtain ⟨u,hu,eq⟩ := cubic P hs
      have size : u.length ≤ N^3 := hu.trans (Nat.pow_le_pow_left (by omega : m ≤ N) 3)
      refine ⟨u,?_,eq⟩
      exact (show (u.length:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast size).trans
        (le_add_of_nonneg_left (by positivity))
  obtain ⟨u,hu,p,hp⟩ := ex
  obtain ⟨v,hv,reach⟩ := enter M reset univ
  rw [card_univ,← sq] at hv
  refine ⟨v++u,?_,p.val,?_⟩
  · rw [List.length_append,Nat.cast_add]
    change (v.length:ℝ)+u.length ≤ δ*(n:ℝ)^3+(n:ℝ)^2+(N:ℝ)^3
    linarith only [hu, show (v.length:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hv]
  · intro x
    let y : Component M z := ⟨M.evalFrom x v, reach x (mem_univ _)⟩
    rw [DFA.evalFrom_of_append]
    exact (eval_component M z y u).symm.trans (congrArg Subtype.val (hp y))

theorem reduction (h : Subcubic Strong.{u,v}) : Subcubic All.{u,v} := by
  intro ε he
  obtain ⟨N,good⟩ := h (ε/2) (by positivity)
  obtain ⟨k,large⟩ := exists_nat_gt (4/ε)
  refine ⟨max k (N^3),?_⟩
  intro α Q _ M _ sync size
  let n := Fintype.card Q
  obtain ⟨w,cost,eq⟩ := lift M sync N (δ := ε/2) (by positivity)
    (fun _ _ P hs sc => good P sc hs)
  have le : (N:ℝ)^3 ≤ n := by exact_mod_cast (max_le_iff.mp size).2
  have kn : (k:ℝ) ≤ n := by exact_mod_cast (max_le_iff.mp size).1
  have sq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have four := (div_le_iff₀ he).mp (large.le.trans kn)
  refine ⟨w,?_,eq⟩
  change (w.length:ℝ) ≤ ε/2*(n:ℝ)^3+(n:ℝ)^2+(N:ℝ)^3 at cost
  change (w.length:ℝ) ≤ ε*(n:ℝ)^3
  linarith only [le,sq,cost,mul_le_mul_of_nonneg_right four (sq_nonneg (n:ℝ))]

/-- If a subcubic reset threshold fails for general synchronizing automata, a strongly connected automaton with a stable sparse minimum image exists. -/
theorem general_obstruction (h : ¬ Subcubic All.{u,v}) :
    ∃ j a, 0 < j ∧ 0 < a ∧ ∀ b, 0 < b → ∃ c, 0 < c ∧
      ∀ N, Witness Strong.{u,v} j a b c N :=
  obstruction (fun _ sc _ => sc) (fun g => h (reduction g))

theorem subcubic (h : BoundedRoutes Strong.{u,v}) : Subcubic All.{u,v} :=
  reduction (subcubic_routes (fun _ sc _ => sc) h)

end CernyFixedReduction
