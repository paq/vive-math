module

public import Cerny.Strong
public import Cerny.Reduction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Uniform Cubic Upper Bound on the Reset Threshold

For every ε > 0, every synchronizing n-state automaton with sufficiently large n
admits a reset word of length at most (9/70 + ε) n³. The state-count threshold depends
neither on the alphabet nor on the transition function. The Cerny conjecture asks for (n−1)².
-/

@[expose] public section

namespace CernyCubic

open CernyReturn

universe u v

/-- Finite version with explicit precision J and state-count threshold. -/
theorem explicit_bound {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q)
    (hsync : Sync M) (J : ℕ) (hj : 100 ≤ J)
    (hn : max J (J * threshold J) ≤ Fintype.card Q) :
    ∃ w : List α, (w.length : ℚ) ≤ (9/70 + 21/(J:ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨small,big⟩ := max_le_iff.mp hn
  exact CernyReduction.reduce M hsync (threshold J) J (by omega) big small
    (fun _ _ A hs sc n => strong A hs sc J hj n)

/-- Asymptotic version with fixed quantifier order for ε and n, using the same evalFrom for hypothesis and conclusion. -/
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q),
      N ≤ Fintype.card Q →
      (∃ w : List α, ∃ q, ∀ x, M.evalFrom x w = q) →
        ∃ w : List α, (w.length : ℝ) ≤ (9/70 + ε) * (Fintype.card Q : ℝ)^3 ∧
          ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨j, hj⟩ := exists_nat_gt (21/ε)
  let J := max 100 j
  have large : 100 ≤ J := le_max_left _ _
  have jp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have le : (21 : ℝ)/J ≤ ε := by
    rw [div_le_iff₀ jp, mul_comm]
    exact (div_le_iff₀ hε).mp (hj.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨max J (J * threshold J), ?_⟩
  intro α Q _ M hn hs
  obtain ⟨w, limit, reset⟩ := explicit_bound M hs J large hn
  have cast := Rat.cast_le (K := ℝ) |>.mpr limit
  push_cast at cast
  exact ⟨w, cast.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl le) (by positivity)), reset⟩

end CernyCubic
