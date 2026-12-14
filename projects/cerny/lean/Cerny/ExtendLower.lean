module

public import Cerny.Preimage
public import Cerny.ExtendMoves

/-!
# Preimage of the Cycle Plus the First t Chain Vertices

Strictly enlarging the set requires at least m occurrences of A and at least k + 2 occurrences of B.
Here 0 ≤ t < k, so the end of the chain is excluded from the set.
-/

@[expose] public section

namespace CernyBridge.Standard

open Sum

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- If A occurs fewer than m times, the preimage size excluding the contribution of −1 on the cycle does not increase. -/
private theorem few_A (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (w : List Bool) (ha : w.count false < m) :
    (pre S w).card + 1 ≤ S.card + (if inl (-1) ∈ pre S w then 1 else 0) := by
  induction w with
  | nil => simp [hr]
  | cons c w ih =>
    cases c with
    | false =>
      rw [List.count_cons_self] at ha
      have hi := ih (by omega)
      have hmoves : inl (-1) ∈ pre S w → inl (-1) ∈ pre S (false :: w) := by
        rw [mem_pre, mem_pre, DFA.evalFrom_cons]
        simpa [machine, A] using enter_zero hm S hr w (by omega)
      rw [card_A]
      by_cases h : inl (-1) ∈ pre S w
      · simpa [h, hmoves h] using hi
      · rw [ite_eq_right h] at hi
        omega
    | true =>
      have hi := ih (by simpa using ha)
      have hc := card_B_block hm S w 1
      simp only [List.replicate_one, List.singleton_append] at hc
      omega

/-- If B occurs at most t times, starting from any vertex on the cycle lands in S. -/
private theorem keep_wheel (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (t : ℕ) (ht : t < k) (hz : ∀ z : Fin k, inr z ∈ S ↔ z.val < t)
    (w : List Bool) (hb : w.count true ≤ t) (x : ZMod m) : inl x ∈ pre S w := by
  induction w generalizing x with
  | nil => simpa using hr x
  | cons c w ih =>
    rw [mem_pre, DFA.evalFrom_cons]
    cases c with
    | false => exact (mem_pre S w _).mp (ih (by simpa using hb) (x + 1))
    | true =>
      rw [List.count_cons_self] at hb
      change (machine m k).evalFrom (B (inl x)) w ∈ S
      rw [B]
      split
      · rw [dite_eq_left (NeZero.pos k)]
        change (machine m k).evalFrom (inr 0) w ∈ S
        rw [eval_chain_zero w (by omega), hz]
        exact hb
      · exact (mem_pre S w _).mp (ih (by omega) x)

/-- Taking preimages loses 1 vertex on the (t + 1)-th B and does not increase up to the k-th B. -/
private theorem few_B (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (t : ℕ) (ht : t < k) (hz : ∀ z : Fin k, inr z ∈ S ↔ z.val < t)
    (w : List Bool) (hb : w.count true ≤ k + 1) :
    (pre S w).card ≤ S.card ∧
    (t < w.count true → w.count true ≤ k → (pre S w).card < S.card) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    cases c with
    | false => simpa [card_A] using ih (by simpa using hb)
    | true =>
      rw [List.count_cons_self] at hb ⊢
      obtain ⟨hi, hj⟩ := ih (by omega)
      have hc := card_B hm S w
      by_cases hk : w.count true < k
      · have hin : inr 0 ∈ pre S w ↔ w.count true < t := by
          rw [mem_pre, eval_chain_zero w hk, hz]
        rw [if_congr hin rfl rfl] at hc
        by_cases hle : w.count true ≤ t
        · rw [ite_eq_left (keep_wheel S hr t ht hz w hle _)] at hc
          split_ifs at hc <;> omega
        · have := hj (by omega) (by omega)
          split_ifs at hc <;> omega
      · have := hj (by omega) (by omega)
        split_ifs at hc <;> omega

private theorem count_AB (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

theorem prefix_lower (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (t : ℕ) (ht : t < k) (hz : ∀ z : Fin k, inr z ∈ S ↔ z.val < t)
    (w : List Bool) (h : S.card < (pre S w).card) : m + k + 2 ≤ w.length := by
  have ha : m ≤ w.count false := by
    by_contra! lt
    have h' := few_A hm S hr w lt
    split_ifs at h' <;> omega
  have hb : k + 1 < w.count true := by
    by_contra! le
    exact (Nat.not_lt.mpr (few_B hm S hr t ht hz w le).1) h
  have := count_AB w
  omega

end CernyBridge.Standard
