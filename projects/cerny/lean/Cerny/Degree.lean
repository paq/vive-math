module

public import Cerny.Intervals

/-!
# Unmerged Subsets and Degrees

Suppose no two vertices of a subset S of the image X merge by the specified time.
On an interval with small degree increment, either the degree is small or the sum of 2 |S| and the degree
does not exceed |X| by much.
-/

@[expose] public section

namespace CernyDegree

open Finset CernyExpansion CernyRanks CernyIntervals CernyTransport CernyReturn CernyThreshold

def divisions (K : ℕ) := 32 * K^3 * (2*K^3 + 4*K^2 + K^8) + 8*K^3 + K

theorem le_divisions (K : ℕ) : K ≤ divisions K := Nat.le_add_left _ _

theorem error_le (K n : ℕ) : n / divisions K * K ≤ n :=
  (Nat.mul_le_mul_left _ (le_divisions K)).trans (Nat.div_mul_le_self _ _)

private theorem costs {k m n D : ℚ} (hk : 0 < k) (hm : 0 < m) (hn : n ≤ m*k)
    (hd : 0 ≤ D)
    (bound : D * (32 * k^3 * (2*k^3 + 4*k^2 + k^8) + 8*k^3 + k) ≤ n) :
    k^2/m * (2*D) ≤ 1/4 ∧
      (2*k^3 + 4*k^2 + k^8) * (k^2/m * (2*D)) ≤ 1/16 := by
  have h1 : 0 ≤ D * (32 * k^3 * (2*k^3 + 4*k^2 + k^8)) := by positivity
  have h2 : 0 ≤ D * (8*k^3) := by positivity
  have h3 : 0 ≤ D * k := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    apply (mul_le_mul_iff_left₀ hk).mp
    linarith only [hn, bound, h1, h3]
  · rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hm]
    apply (mul_le_mul_iff_left₀ hk).mp
    linarith only [hn, bound, h2, h3]

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {K J L s t u d : ℕ}

omit [DecidableEq Q] [DecidableEq X] in
private theorem normalize (hk : 10 ≤ K)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d)
    (hn : Fintype.card Q ≤ Fintype.card X * K)
    (hd : 10 * Fintype.card X ≤ d * K) :
    let r := (K : ℚ)^2 / Fintype.card X
    Bounds (graph M ι s) r K (r*d) (r*(2*(Fintype.card Q / divisions K : ℕ) : ℕ)) := by
  let k := (K : ℚ)
  let m := (Fintype.card X : ℚ)
  let n := (Fintype.card Q : ℚ)
  let D := ((Fintype.card Q / divisions K : ℕ) : ℚ)
  have big : 10 ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by linarith
  have nm : n ≤ m*k := by unfold n m k; exact_mod_cast hn
  have np : 0 < n := by
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
    unfold n
    exact_mod_cast this
  have mp : 0 < m := pos_of_mul_pos_left (np.trans_le nm) kp.le
  have rp : 0 < k^2/m := by positivity
  have dp : 0 ≤ D := Nat.cast_nonneg _
  have cut := Nat.div_mul_le_self (Fintype.card Q) (divisions K)
  have cut' : D * (32 * k^3 * (2*k^3 + 4*k^2 + k^8) + 8*k^3 + k) ≤ n := by
    unfold D k n
    unfold divisions at cut
    exact_mod_cast cut
  obtain ⟨small, cost⟩ := costs kp mp nm dp cut'
  dsimp only
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨rp, big, ?_, sym _ _ _, ?_, ?_, mul_nonneg rp.le (by positivity), small, cost⟩
  · rw [mass, card_univ]
    exact div_mul_cancel₀ _ mp.ne'
  · intro x
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cal.low x)) rp.le
  · have h : 10 * m ≤ d * k := by unfold m k; exact_mod_cast hd
    rw [div_mul_eq_mul_div, le_div_iff₀ mp]
    change 10*k*m ≤ k^2*d
    linarith only [mul_le_mul_of_nonneg_right h kp.le]

theorem disparity (hk : 10 ≤ K) (st : Stable M v (2*K+2) (divisions K) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d)
    (S : Finset X) (size : Fintype.card Q ≤ S.card * K)
    (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
    d * K < 10 * Fintype.card X ∨
      (2 * S.card + d) * K ≤ Fintype.card X * K + 20 * Fintype.card X := by
  refine or_iff_not_imp_left.mpr fun low => ?_
  have mn := Fintype.card_le_of_surjective _ p.onto
  have nm := size.trans (Nat.mul_le_mul_right K (card_le_univ S))
  have h := normalize hk cal nm (not_lt.mp low)
  have hs := h.unit (U := S) (mn.trans (size.trans (Nat.mul_le_mul_left _ (by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)))))
  have budget := cal.width
  rw [show 2*K+2-1 = 2*K+1 by omega] at budget
  have change (x : X) :
      (graph M ι u x).card ≤ (graph M ι s x).card + 2 * (Fintype.card Q / divisions K) :=
    (cal.high x).trans (Nat.add_le_add_right (cal.low x) _)
  have res := at_time M ι v π p.factor p.onto sc hsync h le_rfl budget.le
    (fun w hw => (st.core_rank p w (by
      have := Nat.mul_le_mul_right (Fintype.card Q + v.length)
        (show 2*K+1 ≤ 2*K+2 by omega)
      omega)).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _)) change hs hs
    (fun x hx y hy ne hm => indep x hx y hy ne (hm.mono (by
      have := cal.inside
      omega)))
  let k := (K : ℚ)
  let m := (Fintype.card X : ℚ)
  have kp : 0 < k := by unfold k; exact_mod_cast (show 0 < K by omega)
  have mp : 0 < m := by
    unfold m
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty X from ⟨π M.start⟩)
  suffices (2*(S.card : ℚ) + d) * k ≤ m*k + 20*m by unfold k m at this; exact_mod_cast this
  apply (mul_le_mul_iff_left₀ kp).mp
  change k^2/m * S.card + k^2/m * S.card + k^2/m * d ≤ k^2 + 20*k at res
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, div_le_iff₀ mp] at res
  linarith only [res]

end CernyDegree
