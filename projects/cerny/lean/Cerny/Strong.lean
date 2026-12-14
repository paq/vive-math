module

public import Cerny.Compression

/-!
# Cubic upper bound for strongly connected synchronizing automata

Fix a precision parameter J in advance; when the number of states n exceeds an explicit threshold,
construct a synchronizing word of length at most (9/70 + 20/J) n³.
-/

@[expose] public section

namespace CernyCubic

open CernyReturn CernyRanks CernyIntervals CernyDegree CernyGreedy
open CernyCompression CernyRates

def threshold (J : ℕ) := max (J^3) (cutoff (2*(J^8)+2) (divisions (J^8)) J)

theorem strong {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (hsync : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (J : ℕ) (hj : 100 ≤ J) (hn : threshold J ≤ Fintype.card Q) :
    ∃ w : List α, (w.length : ℚ) ≤ (9/70 + 20/(J:ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  classical
  obtain ⟨size, bound⟩ := max_le_iff.mp hn
  have jp : 0 < J := by omega
  have hp := (show 0 < J^8 by positivity).trans_le (le_divisions _)
  obtain ⟨v,st⟩ := stable M hp bound
  obtain ⟨g,best⟩ := minimum M (2*Fintype.card Q^2)
  have jn : J ≤ Fintype.card Q :=
    (show J ≤ J^3 by simpa using Nat.pow_le_pow_right jp (show 1 ≤ 3 by decide)).trans size
  have span : J * spanTime (Fintype.card Q) J v.length ≤ Fintype.card Q^2 := st.bounded
  have short : v.length ≤ Fintype.card Q^2 :=
    (Nat.le_add_left _ _).trans ((span_large jp _ _).trans ((Nat.le_mul_of_pos_left _ jp).trans span))
  have rank := best.low v (by omega)
  have np : 0 < Fintype.card Q := jp.trans_le jn
  refine greedy M hsync J hj jn g best.short (defect _ (states M v).card) (defect_nonneg _ _)
    (fraction_mono np rank) ?_
  intro S _ hs large
  have step := compress hj size st (of_image M v) sc hsync best S hs large
  rwa [Fintype.card_coe] at step

end CernyCubic
