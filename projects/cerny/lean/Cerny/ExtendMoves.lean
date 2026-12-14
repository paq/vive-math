module

public import Cerny.Standard

/-! # Moves Required for Preimage Extension

Letter A is represented by false and letter B by true. On the cycle, the count of A,
and on the chain, the count of B determines the reachable distance.
-/

@[expose] public section

namespace CernyBridge.Standard

open Sum

private theorem interior {m k : ℕ} [NeZero m] [Fact (1 < m)]
    (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S) (w : List Bool)
    (x : ZMod m) (hx : 0 < x.val) (ha : x.val + w.count false + 2 ≤ m) :
    (machine m k).evalFrom (inl x) w ∈ S := by
  induction w generalizing x with
  | nil => exact hr x
  | cons c w ih =>
    rw [DFA.evalFrom_cons]
    cases c with
    | false =>
      rw [List.count_cons_self] at ha
      have he : (x + 1).val = x.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      exact ih (x + 1) (by omega) (by omega)
    | true =>
      have h0 := ZMod.val_pos.mp hx
      have h1 : x ≠ -1 := by
        intro e
        rw [e, ZMod.val_neg_of_ne_zero, ZMod.val_one] at ha
        omega
      simpa [machine, B, h0, h1] using ih x hx (by simpa using ha)

/-- If a word with at most m − 2 occurrences of A sends −1 into S (containing the cycle), it also sends 0 into S. -/
theorem enter_zero {m k : ℕ} [NeZero m] [NeZero k] (hm : 3 ≤ m)
    (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S) (w : List Bool)
    (ha : w.count false + 2 ≤ m)
    (h : (machine m k).evalFrom (inl (-1)) w ∈ S) :
    (machine m k).evalFrom (inl 0) w ∈ S := by
  cases w with
  | nil => exact hr 0
  | cons c w =>
    cases c with
    | false =>
      have : Fact (1 < m) := ⟨by omega⟩
      rw [List.count_cons_self] at ha
      rw [DFA.evalFrom_cons]
      change (machine m k).evalFrom (inl (0 + 1)) w ∈ S
      rw [zero_add]
      apply interior S hr
      · simp [ZMod.val_one]
      · rw [ZMod.val_one]
        omega
    | true =>
      simpa [DFA.evalFrom_cons, machine, B, NeZero.pos k] using h

private theorem eval_chain {m k : ℕ} (w : List Bool) (z : Fin k)
    (hb : z.val + w.count true < k) :
    (machine m k).evalFrom (inr z) w = inr ⟨z.val + w.count true, hb⟩ := by
  induction w generalizing z with
  | nil => rfl
  | cons c w ih =>
    rw [DFA.evalFrom_cons]
    cases c with
    | false =>
      change (machine m k).evalFrom (inr z) w = _
      rw [ih z (by simpa using hb)]
      exact congrArg Sum.inr (Fin.ext (by simp))
    | true =>
      simp at hb
      have hstep : z.val + 1 < k := by omega
      change (machine m k).evalFrom (B (inr z)) w = _
      rw [B, dite_eq_left hstep]
      rw [ih _ (by dsimp; omega)]
      exact congrArg Sum.inr (Fin.ext (by simp; omega))

/-- Index chain vertices from 0; applying B i < k times from the start reaches index i. -/
theorem eval_chain_zero {m k : ℕ} [NeZero k] (w : List Bool) (hb : w.count true < k) :
    (machine m k).evalFrom (inr 0) w = inr ⟨w.count true, hb⟩ := by
  simpa using (eval_chain (m := m) w (0 : Fin k) (by simpa using hb))

end CernyBridge.Standard
