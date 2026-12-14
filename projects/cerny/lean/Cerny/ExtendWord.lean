module

public import Cerny.Preimage

/-!
# Extending Word for the Cycle Preimage

The word B A^(m−1) B^k A B maps all cycle vertices and the end of the chain into the cycle.
Handles the case of a nonempty chain.
-/

@[expose] public section

namespace CernyBridge.Standard

open Sum

def extender (m k : ℕ) : List Bool :=
  [true] ++ List.replicate (m-1) false ++ List.replicate k true ++ [false, true]

variable {m k : ℕ}

private theorem stay (k : ℕ) (x : ZMod m) (hx : ¬(x = 0 ∨ x = -1)) (j : ℕ) :
    (machine m k).evalFrom (inl x) (List.replicate j true) = inl x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih]
    simp [machine, B, hx]

theorem extends_wheel [NeZero m] [NeZero k] (hm : 3 ≤ m) :
    (extender m k).length = m+k+2 ∧
    (∀ x : ZMod m, ((machine m k).evalFrom (inl x) (extender m k)).isLeft = true) ∧
    ∃ z : Fin k, ((machine m k).evalFrom (inr z) (extender m k)).isLeft = true := by
  constructor
  · simp [extender]
    omega
  have first (q : ZMod m ⊕ Fin k) :
      (machine m k).evalFrom q (extender m k) =
      (machine m k).evalFrom ((B q).map (fun x => x + -1) id)
        (List.replicate k true ++ [false, true]) := by
    rw [extender, List.append_assoc (_ ++ _) _ _, DFA.evalFrom_of_append,
      DFA.evalFrom_of_append _ q [true], DFA.evalFrom_singleton, run_A, Nat.cast_sub (NeZero.pos m),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
    rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have send (x : ZMod m) (hx : x = 0 ∨ x = -1) :
      B (inl x : ZMod m ⊕ Fin (k+1)) = inr 0 := by simp [B, hx]
  have hlast : (machine m (k+1)).evalFrom (inr 0) (List.replicate k true) = inr (Fin.last k) := by
    have h := run_B (m := m) (k := k+1) (k+1) (by omega) le_rfl
    rw [List.replicate_succ, DFA.evalFrom_cons] at h
    simpa [machine, B, Fin.last] using h
  have head : (machine m (k+1)).evalFrom (inr 0) (List.replicate (k+1) true) = inl 0 := by
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, hlast]
    simp [machine, B]
  have edge (x : ZMod m) (hx : x = 0 ∨ x = -1) :
      ((machine m (k+1)).evalFrom (inl x)
        (List.replicate (k+1) true ++ [false, true])).isLeft = true := by
    rw [DFA.evalFrom_of_append, List.replicate_succ, DFA.evalFrom_cons _ (inl x) true]
    have step : (machine m (k+1)).step (inl x) true = inr 0 := send x hx
    rw [step, hlast]
    simp [machine, A, B]
  constructor
  · intro x
    rw [first]
    by_cases h : x = 0 ∨ x = -1
    · rw [send x h, Sum.map_inr, id_eq, DFA.evalFrom_of_append, head]
      have : Fact (1 < m) := ⟨by omega⟩
      have : Fact (2 < m) := ⟨hm⟩
      simp [machine, A, B, ZMod.neg_one_ne_one.symm]
    · rw [B, ite_eq_right h, Sum.map_inl]
      by_cases he : x + -1 = 0 ∨ x + -1 = -1
      · exact edge _ he
      · rw [DFA.evalFrom_of_append, stay _ _ he]
        simp [machine, A, B, h]
  · refine ⟨Fin.last k, ?_⟩
    rw [first]
    simpa [B] using edge (-1) (Or.inr rfl)

end CernyBridge.Standard
