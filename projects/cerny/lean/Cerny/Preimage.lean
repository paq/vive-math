module

public import Cerny.Standard

/-!
# Preimages and letter iteration in standard form

A is a permutation, and B is a permutation outside −1.
Hence for any number of iterations of B, the change in preimage cardinality equals the change in membership of −1.
-/

@[expose] public section

namespace CernyBridge.Standard
open Finset Sum

variable {m k : ℕ} [NeZero m]

def pre (S : Finset (ZMod m ⊕ Fin k)) (w : List Bool) : Finset (ZMod m ⊕ Fin k) :=
  univ.filter fun q => (machine m k).evalFrom q w ∈ S

theorem mem_pre (S : Finset (ZMod m ⊕ Fin k)) (w : List Bool) (q : ZMod m ⊕ Fin k) :
    q ∈ pre S w ↔ (machine m k).evalFrom q w ∈ S := by
  simp [pre]

@[simp] theorem pre_nil (S : Finset (ZMod m ⊕ Fin k)) : pre S [] = S := by
  ext q
  simp [mem_pre]

private def parts (T : Finset (ZMod m ⊕ Fin k)) (w : List Bool) : Core m k :=
  (univ.filter fun x => inl x ∈ pre T w, univ.filter fun z => inr z ∈ pre T w)

private theorem join_parts (T : Finset (ZMod m ⊕ Fin k)) (w : List Bool) :
    (parts T w).1.disjSum (parts T w).2 = pre T w := by
  ext q
  cases q <;> simp [parts]

private theorem before (T : Finset (ZMod m ⊕ Fin k)) (c : Bool) (w : List Bool)
    (f : ZMod m ⊕ Fin k → ZMod m ⊕ Fin k) (h : ∀ q, f q = (machine m k).step q c) :
    pre T (c :: w) = (pull f (parts T w)).1.disjSum (pull f (parts T w)).2 := by
  ext q
  rw [mem_pull, join_parts, mem_pre, mem_pre, DFA.evalFrom_cons, h]

theorem card_A (T : Finset (ZMod m ⊕ Fin k)) (w : List Bool) :
    (pre T (false :: w)).card = (pre T w).card := by
  have h := before T false w (spin (Equiv.refl _)) (by rintro (_ | _) <;> rfl)
  change pre T (false :: w) = (turn (Equiv.refl _) (parts T w)).1.disjSum
    (turn (Equiv.refl _) (parts T w)).2 at h
  have he := turn_cards (Equiv.refl _) (parts T w)
  rw [h, card_disjSum, he.1, he.2, ← card_disjSum, join_parts]

variable [NeZero k]

theorem card_B (hm : 3 ≤ m) (T : Finset (ZMod m ⊕ Fin k)) (w : List Bool) :
    (pre T (true :: w)).card + (if inl (-1) ∈ pre T w then 1 else 0) =
    (pre T w).card + (if inr 0 ∈ pre T w then 1 else 0) := by
  have : Fact (1 < m) := ⟨by omega⟩
  have hne : (0 : ZMod m) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  let C := letter k hne
  let S := parts T w
  have h := before T true w C.act (letter_act hne)
  change pre T (true :: w) = (C.back S).1.disjSum (C.back S).2 at h
  have hs : (pre T w).card = S.1.card + S.2.card :=
    by rw [← card_disjSum, show S.1.disjSum S.2 = _ from join_parts T w]
  have hr : inl (-1) ∈ pre T w ↔ C.r ∈ S.1 := by simp [S, parts, C, letter]
  have hz : inr 0 ∈ pre T w ↔ C.ord 0 ∈ S.2 := by simp [S, parts, C, letter]
  rw [h, card_disjSum, hs, if_congr hr rfl rfl, if_congr hz rfl rfl]
  have l := C.left_count S
  have r := C.right_count S
  omega

theorem card_B_block (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (w : List Bool) (j : ℕ) :
    (pre S (List.replicate j true ++ w)).card + (if inl (-1) ∈ pre S w then 1 else 0) =
    (pre S w).card + (if inl (-1) ∈ pre S (List.replicate j true ++ w) then 1 else 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    let v := List.replicate j true ++ w
    have he : inl (-1) ∈ pre S (true :: v) ↔ inr 0 ∈ pre S v := by
      rw [mem_pre, mem_pre, DFA.evalFrom_cons]
      simp [machine, B, NeZero.pos k]
    rw [if_congr he rfl rfl]
    have := card_B hm S v
    unfold v at this ⊢
    omega

omit [NeZero k] in
theorem card_A_block (S : Finset (ZMod m ⊕ Fin k)) (w : List Bool) (j : ℕ) :
    (pre S (List.replicate j false ++ w)).card = (pre S w).card := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.cons_append, card_A, ih]

omit [NeZero m] [NeZero k] in
theorem run_A (q : ZMod m ⊕ Fin k) (j : ℕ) :
    (machine m k).evalFrom q (List.replicate j false) =
      q.map (fun x => x + (j : ZMod m)) id := by
  induction j with
  | zero => cases q <;> simp
  | succ j ih =>
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih]
    cases q <;> simp [machine, A, add_assoc]

omit [NeZero m] in
theorem run_B (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    (machine m k).evalFrom (inl (-1)) (List.replicate j true) = inr (⟨j-1, by omega⟩ : Fin k) := by
  change 1 ≤ j at hj
  induction j, hj using Nat.le_induction with
  | base => simp [machine, B, NeZero.pos k]
  | succ j hj ih =>
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih (by omega)]
    change B (inr (⟨j-1, by omega⟩ : Fin k)) = _
    rw [B, dite_eq_left (by dsimp; omega)]
    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

omit [NeZero m] in
theorem run_B_full :
    (machine m k).evalFrom (inl (-1)) (List.replicate (k+1) true) = inl 0 := by
  rw [List.replicate_succ', DFA.evalFrom_append_singleton, run_B k (NeZero.pos k) le_rfl]
  have h : ¬ k-1+1 < k := by omega
  simp [machine, B, h]

end CernyBridge.Standard
