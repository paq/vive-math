module

public import Cerny.Preimage

/-!
# Preimage Extension for Sets Containing the Cycle

Take preimages under B^d A^(m−1) B A B^a from right to left.
Choose a and d so that the size changes by -1, +1, +1 across the three B blocks.
-/

@[expose] public section

namespace CernyBridge.Standard

open Sum

variable {m k : ℕ} [NeZero m] [NeZero k]

private def spread (m a d : ℕ) : List Bool :=
  List.replicate d true ++ (List.replicate (m-1) false ++ true :: false :: List.replicate a true)

omit [NeZero m] in
private theorem skip_turn (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (t : ℕ) (w : List Bool) :
    (machine m k).evalFrom (inl (-1))
        (List.replicate j true ++ (List.replicate t false ++ w)) =
      (machine m k).evalFrom (inl (-1)) (List.replicate j true ++ w) := by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append _ _ (List.replicate t false),
    DFA.evalFrom_of_append, run_B j hj hjk, run_A]
  rfl

/-- Check the vertex needed for the final increment; A can be omitted while on the chain. -/
private theorem hit (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (a d : ℕ) (hd : 0 < d) (hdk : d ≤ k)
    (h : (machine m k).evalFrom (inl (-1)) (List.replicate (d+1+a) true) ∈ S) :
    inl (-1) ∈ pre S (spread m a d) := by
  rw [mem_pre, spread, skip_turn d hd hdk, ← List.singleton_append,
    ← List.append_assoc, ← List.replicate_succ']
  by_cases he : d = k
  · subst d
    have : Fact (1 < m) := ⟨by omega⟩
    have : Fact (2 < m) := ⟨hm⟩
    have stay (j : ℕ) : (machine m k).evalFrom (inl 1) (List.replicate j true) = inl 1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih]
        simp [machine, B, ZMod.neg_one_ne_one.symm]
    rw [DFA.evalFrom_of_append, run_B_full, DFA.evalFrom_cons]
    change (machine m k).evalFrom (inl (0 + 1)) (List.replicate a true) ∈ S
    rw [zero_add, stay]
    exact hr _
  · change (machine m k).evalFrom (inl (-1))
      (List.replicate (d+1) true ++ (List.replicate 1 false ++ List.replicate a true)) ∈ S
    rw [skip_turn (k := k) (d+1) (by omega) (by omega) 1,
      ← List.replicate_add]
    exact h

private theorem expand_full (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k))
    (hr : ∀ x, inl x ∈ S) (a d : ℕ) (ha : 0 < a) (hak : a ≤ k) (hd : 0 < d) (hdk : d ≤ k)
    (hmiss : inr (⟨a-1, by omega⟩ : Fin k) ∉ S)
    (hnext : (machine m k).evalFrom (inl (-1)) (List.replicate (a+1) true) ∈ S)
    (hend : (machine m k).evalFrom (inl (-1)) (List.replicate (d+1+a) true) ∈ S) :
    S.card < (pre S (spread m a d)).card := by
  let u := List.replicate a true
  let v := List.replicate (m-1) false ++ true :: false :: u
  have miss : inl (-1) ∉ pre S u := by
    rw [mem_pre, run_B a ha hak]
    exact hmiss
  have left : inl (-1) ∉ pre S (false :: u) := by
    rw [mem_pre, DFA.evalFrom_cons]
    rw [mem_pre] at miss
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    unfold u at miss ⊢
    rw [hj, List.replicate_succ, DFA.evalFrom_cons] at miss ⊢
    simpa [machine, A, B] using miss
  have right : inr 0 ∈ pre S (false :: u) := by
    rw [mem_pre, DFA.evalFrom_cons]
    rw [List.replicate_succ, DFA.evalFrom_cons] at hnext
    simpa [machine, A, B, NeZero.pos k, u] using hnext
  have before : inl (-1) ∉ pre S v := by
    have : Fact (1 < m) := ⟨by omega⟩
    have : Fact (2 < m) := ⟨hm⟩
    have fixed : ¬ ((-1 : ZMod m) + -1 = 0 ∨ (-1 : ZMod m) + -1 = -1) := by
      rw [← neg_eq_iff_add_eq_zero, add_eq_left]
      simp [ZMod.neg_one_ne_one.symm]
    rw [mem_pre] at miss ⊢
    unfold v
    rw [DFA.evalFrom_of_append, run_A, Sum.map_inl, Nat.cast_sub (NeZero.pos m),
      ZMod.natCast_self, Nat.cast_one, zero_sub, DFA.evalFrom_cons, DFA.evalFrom_cons]
    change (machine m k).evalFrom (A (B (inl (-1 + -1)))) u ∉ S
    rw [B, ite_eq_right fixed, A, add_assoc, neg_add_cancel, add_zero]
    exact miss
  have first := card_B_block hm S [] a
  rw [List.append_nil, pre_nil, ite_eq_left (hr _), ite_eq_right miss] at first
  change (pre S u).card + 1 = S.card + 0 at first
  have middle := card_B hm S (false :: u)
  rw [ite_eq_right left, ite_eq_left right, card_A] at middle
  have turn : (pre S v).card = (pre S (true :: false :: u)).card := card_A_block _ _ _
  have last := card_B_block hm S v d
  have inside : inl (-1) ∈ pre S (List.replicate d true ++ v) := hit hm S hr a d hd hdk hend
  rw [ite_eq_right before, ite_eq_left inside] at last
  change S.card < (pre S (List.replicate d true ++ v)).card
  omega

theorem extend_gap (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (i : ℕ) (hi : 0 < i) (hik : i < k) (h0 : inr (⟨i-1, by omega⟩ : Fin k) ∉ S)
    (h1 : inr (⟨i, hik⟩ : Fin k) ∈ S) :
    ∃ w : List Bool, w.length ≤ m+k+1 ∧ S.card < (pre S w).card := by
  refine ⟨spread m i (k-i), ?_, expand_full hm S hr i (k-i) hi hik.le (by omega)
    (by omega) h0 ?_ ?_⟩
  · simp [spread]
    omega
  · rw [run_B (i+1) (by omega) hik]
    exact h1
  · rw [show k-i+1+i = k+1 by omega, run_B_full]
    exact hr _

theorem extend_prefix (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (h0 : inr (0 : Fin k) ∈ S) (hlast : inr (⟨k-1, by have := NeZero.pos k; omega⟩ : Fin k) ∉ S) :
    ∃ w : List Bool, w.length ≤ m+k+2 ∧ S.card < (pre S w).card := by
  refine ⟨spread m k 1, ?_, expand_full hm S hr k 1 (NeZero.pos k) le_rfl (by decide)
    (NeZero.pos k) hlast ?_ ?_⟩
  · simp [spread]
    omega
  · rw [run_B_full]
    exact hr _
  · rw [show 1+1+k = k+1+1 by omega, List.replicate_succ', DFA.evalFrom_append_singleton,
      run_B_full]
    simpa [machine, B, NeZero.pos k] using h0

end CernyBridge.Standard
