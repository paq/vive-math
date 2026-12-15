module

public import Cerny.Strong
public import Cerny.Criterion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Uniform cubic upper bound on the reset threshold

For every ε > 0, every synchronizing n-state automaton with sufficiently large n
admits a reset word of length at most (109777747/10^9 + ε) n³; in particular,
strictly less than 11n³/100 for sufficiently large n. The threshold on n depends
on neither the alphabet nor the transition function. The Černý conjecture asks
for the bound (n−1)².
-/

@[expose] public section

namespace CernyCubic

open CernyReturn CernyOnset CernyBudget

universe u v

/-- For the earlier coefficient, both the precision J and the state-count threshold can be given explicitly. -/
theorem explicit_bound {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q)
    (hsync : Sync M) (J : ℕ) (hj : 100 ≤ J)
    (hn : max J (J * threshold J) ≤ Fintype.card Q) :
    ∃ w : List α, (w.length : ℚ) ≤ (749/5832 + 21/(J:ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨small,big⟩ := max_le_iff.mp hn
  exact CernyReduction.reduce M hsync (threshold J) J (by omega) big small
    (fun _ _ A hs sc n => strong A hs sc J hj n)

/-- Asymptotic version with fixed quantifier order for ε and n; both synchronizability and the conclusion are written with evalFrom. -/
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q),
      N ≤ Fintype.card Q →
      (∃ w : List α, ∃ q, ∀ x, M.evalFrom x w = q) →
        ∃ w : List α, (w.length : ℝ) ≤ (109777747/10^9 + ε) * (Fintype.card Q : ℝ)^3 ∧
          ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨J₀, enough⟩ := CernyOnset.sufficient
  obtain ⟨j, hj⟩ := exists_nat_gt (26/ε)
  let J := max (max J₀ CernyContact.classes) j
  have ready := enough J ((le_max_left _ _).trans (le_max_left _ _))
  have big : CernyContact.classes ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have jp : (0 : ℝ) < J := by
    exact_mod_cast (show 0 < J by have := ready.scale; omega)
  have le : (26 : ℝ)/J ≤ ε := by
    rw [div_le_iff₀ jp, mul_comm]
    exact (div_le_iff₀ hε).mp (hj.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨max J (J * onset J), ?_⟩
  intro α Q _ M hn hs
  obtain ⟨w, limit, reset⟩ := general M hs ready big hn
  unfold goal at limit
  have cast := Rat.cast_le (K := ℝ) |>.mpr limit
  push_cast at cast
  exact ⟨w, cast.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl le) (by positivity)), reset⟩

/-- Strictly below 1/9 including error terms, with no assumptions on strong connectivity or alphabet size. -/
theorem one_ninth :
    ∃ N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q),
      N ≤ Fintype.card Q →
      (∃ w : List α, ∃ q, ∀ x, M.evalFrom x w = q) →
        ∃ w : List α, 9*w.length < Fintype.card Q ^ 3 ∧
          ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨J₀, enough⟩ := CernyOnset.sufficient
  let J := max J₀ CernyContact.classes
  have ready := enough J (le_max_left _ _)
  have big : CernyContact.classes ≤ J := le_max_right _ _
  refine ⟨max J (J * onset J), ?_⟩
  intro α Q _ M hn hs
  obtain ⟨w, limit, reset⟩ := general M hs ready big hn
  have small : goal + 26/(J:ℚ) < 1/9 := by
    unfold goal
    rw [show (26:ℚ)/J = 26*(1/J) by ring]
    linarith only [ready.tiny]
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have bound : 9*(w.length:ℚ) < (Fintype.card Q : ℚ)^3 := by
    linarith only [limit,mul_lt_mul_of_pos_right small (show 0 < (Fintype.card Q:ℚ)^3 by positivity)]
  exact ⟨w,by exact_mod_cast bound,reset⟩

/-- Strict inequality with coefficient 11/100 stated purely in integers. -/
theorem eleven_hundredths :
    ∃ N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q),
      N ≤ Fintype.card Q →
      (∃ w : List α, ∃ q, ∀ x, M.evalFrom x w = q) →
        ∃ w : List α, 100*w.length < 11*Fintype.card Q ^ 3 ∧
          ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨J₀, enough⟩ := CernyOnset.sufficient
  let J := max J₀ CernyContact.classes
  have ready := enough J (le_max_left _ _)
  have big : CernyContact.classes ≤ J := le_max_right _ _
  refine ⟨max J (J * onset J), ?_⟩
  intro α Q _ M hn hs
  obtain ⟨w, limit, reset⟩ := general M hs ready big hn
  have small : goal + 26/(J:ℚ) < 11/100 := by
    unfold goal
    rw [show (26:ℚ)/J = 26*(1/J) by ring]
    linarith only [ready.tiny]
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have bound : 100*(w.length:ℚ) < 11*(Fintype.card Q : ℚ)^3 := by
    linarith only [limit,mul_lt_mul_of_pos_right small (show 0 < (Fintype.card Q:ℚ)^3 by positivity)]
  exact ⟨w,by exact_mod_cast bound,reset⟩

end CernyCubic
