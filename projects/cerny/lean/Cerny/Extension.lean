module

public import Cerny.ExtendWord
public import Cerny.ExtendLower
public import Cerny.ExtendFull

/-!
# Minimum Extension Length for Preimages

Consider preimages of all nonempty proper subsets in the cycle-and-chain normal form.
-/

@[expose] public section

namespace CernyBridge.Standard
open Finset Sum

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- If the cycle is missing a vertex, a word with i copies of B and j copies of A suffices. -/
theorem extend_incomplete (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hs : S.Nonempty)
    (hole : ∃ x, inl x ∉ S) :
    ∃ w : List Bool, w.length ≤ m+k ∧ S.card < (pre S w).card := by
  obtain ⟨x, hx⟩ := hole
  suffices ∃ i j : ℕ, i ≤ k+1 ∧ j < m ∧
      inl (-1) ∉ pre S (List.replicate j false) ∧
      inl (-1) ∈ pre S (List.replicate i true ++ List.replicate j false) by
    obtain ⟨i, j, hi, hj, h₀, h₁⟩ := this
    refine ⟨List.replicate i true ++ List.replicate j false, by simp; omega, ?_⟩
    have ha := card_A_block S [] j
    simp only [List.append_nil, pre_nil] at ha
    have hb := card_B_block hm S (List.replicate j false) i
    rw [ite_eq_left h₁, ite_eq_right h₀, ha] at hb
    omega
  by_cases hz : ∃ z, inr z ∈ S
  · obtain ⟨z, hz⟩ := hz
    refine ⟨z.val+1, (x+1).val, by omega, ZMod.val_lt _, ?_, ?_⟩
    · simpa [mem_pre, run_A, ZMod.natCast_zmod_val, add_left_comm] using hx
    · rw [mem_pre, DFA.evalFrom_of_append, run_B _ (by omega) (by omega), run_A]
      simpa using hz
  · let P := univ.filter fun y => inl y ∈ S
    have hp : 0 < P.card := by
      obtain ⟨y | z, hy⟩ := hs
      · exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      · exact (hz ⟨z, hy⟩).elim
    have hp' : P.card < m := by
      refine lt_of_lt_of_eq (card_lt_card (t := univ) ?_) ?_
      · exact ssubset_def.mpr ⟨subset_univ _, fun h => hx (mem_filter.mp (h (mem_univ x))).2⟩
      · rw [card_univ, ZMod.card]
    obtain ⟨_, j, hj, hit, miss⟩ := cross_all (generates m) hp hp'
    refine ⟨k+1, j, le_rfl, hj, ?_, ?_⟩
    · simpa [P, mem_pre, run_A] using miss
    · rw [mem_pre, DFA.evalFrom_of_append, run_B_full, run_A]
      exact (mem_filter.mp hit).2

/-- Proper subset consisting of the full cycle and the first t chain vertices. -/
def RingPrefix (S : Finset (ZMod m ⊕ Fin k)) : Prop :=
  (∀ x, inl x ∈ S) ∧ ∃ t : ℕ, t < k ∧ ∀ z : Fin k, inr z ∈ S ↔ z.val < t

/-- The full cycle with no chain vertices. -/
def wheel (m k : ℕ) [NeZero m] : Finset (ZMod m ⊕ Fin k) :=
  (univ : Finset (ZMod m)).disjSum (∅ : Finset (Fin k))

theorem shortest_extension (hm : 3 ≤ m) :
    ((extender m k).length = m+k+2 ∧ m < (pre (wheel m k) (extender m k)).card) ∧
    ∀ w : List Bool, m < (pre (wheel m k) w).card → m+k+2 ≤ w.length := by
  have hc : (wheel m k).card = m := by simp [wheel, ZMod.card]
  obtain ⟨hl, hr, z, hz⟩ := extends_wheel (k := k) hm
  have iff_left (q : ZMod m ⊕ Fin k) : q ∈ wheel m k ↔ q.isLeft = true := by
    cases q <;> simp [wheel]
  refine ⟨⟨hl, lt_of_eq_of_lt hc.symm (card_lt_card ?_)⟩, ?_⟩
  · refine ssubset_def.mpr ⟨?_, ?_⟩
    · rintro (x | i) hq
      · rw [mem_pre, iff_left]
        exact hr x
      · simp [wheel] at hq
    · intro hsub
      have h : inr z ∈ pre (wheel m k) (extender m k) := by
        rw [mem_pre, iff_left]
        exact hz
      simpa [wheel] using hsub h
  · intro w h
    exact prefix_lower hm _ (by simp [wheel]) 0 (NeZero.pos k) (by simp [wheel]) w
      (hc.trans_lt h)

omit [NeZero k] in
private theorem prefix_or_gap (S : Finset (ZMod m ⊕ Fin k)) (hr : ∀ x, inl x ∈ S)
    (hp : S ≠ univ) :
    RingPrefix S ∨ ∃ i : ℕ, ∃ hi : 0 < i, ∃ hik : i < k,
      inr (⟨i-1, by omega⟩ : Fin k) ∉ S ∧ inr (⟨i, hik⟩ : Fin k) ∈ S := by
  classical
  by_cases gap : ∃ i : ℕ, ∃ hi : 0 < i, ∃ hik : i < k,
      inr (⟨i-1, by omega⟩ : Fin k) ∉ S ∧ inr (⟨i, hik⟩ : Fin k) ∈ S
  · exact Or.inr gap
  have missing : ∃ i : ℕ, ∃ hi : i < k, inr (⟨i, hi⟩ : Fin k) ∉ S := by
    by_contra! h
    apply hp
    exact eq_univ_of_forall (by rintro (x | z); exact hr x; exact h z.val z.isLt)
  let t := Nat.find missing
  obtain ⟨ht, hf⟩ := Nat.find_spec missing
  have absent (j : ℕ) (hj : t ≤ j) (hjk : j < k) : inr (⟨j, hjk⟩ : Fin k) ∉ S := by
    induction j, hj using Nat.le_induction with
    | base => exact hf
    | succ j hj ih => exact fun h => gap ⟨j+1, by omega, hjk, ih (by omega), h⟩
  refine Or.inl ⟨hr, t, ht, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · exact lt_of_not_ge fun h => absent z.val h z.isLt hz
  · exact Classical.byContradiction fun h => Nat.find_min missing hz ⟨z.isLt, h⟩

private theorem prefix_upper (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k)) (hp : RingPrefix S) :
    ∃ w : List Bool, w.length ≤ m+k+2 ∧ S.card < (pre S w).card := by
  obtain ⟨hr, t, ht, hz⟩ := hp
  cases t with
  | zero =>
    have hS : S = wheel m k := by
      ext q
      cases q <;> simp [hr, hz, wheel]
    rw [hS]
    obtain ⟨hl, hw⟩ := (shortest_extension (k := k) hm).1
    exact ⟨extender m k, hl.le, by simpa [show (wheel m k).card = m by simp [wheel, ZMod.card]] using hw⟩
  | succ t =>
    refine extend_prefix hm _ hr ((hz _).mpr (by simp)) ?_
    rw [hz]
    dsimp
    omega

/-- For any nonempty proper subset, n+2 steps suffice.
Sets for which n+1 steps are insufficient are precisely the full cycle plus some prefix of the chain. -/
theorem extension_classification (hm : 3 ≤ m) (S : Finset (ZMod m ⊕ Fin k))
    (hs : S.Nonempty) (hp : S ≠ univ) :
    (∃ w : List Bool, w.length ≤ m+k+2 ∧ S.card < (pre S w).card) ∧
    ((∀ w : List Bool, S.card < (pre S w).card → m+k+2 ≤ w.length) ↔ RingPrefix S) := by
  by_cases h : RingPrefix S
  · refine ⟨prefix_upper hm S h, iff_of_true ?_ h⟩
    obtain ⟨hr, t, ht, hz⟩ := h
    exact prefix_lower hm S hr t ht hz
  have fast : ∃ w : List Bool, w.length ≤ m+k+1 ∧ S.card < (pre S w).card := by
    by_cases hr : ∀ x, inl x ∈ S
    · obtain ⟨i, hi, hik, h0, h1⟩ := (prefix_or_gap S hr hp).resolve_left h
      exact extend_gap hm S hr i hi hik h0 h1
    · obtain ⟨w, hw, he⟩ := extend_incomplete hm S hs (not_forall.mp hr)
      exact ⟨w, by omega, he⟩
  obtain ⟨w, hw, he⟩ := fast
  refine ⟨⟨w, by omega, he⟩, iff_of_false ?_ h⟩
  exact fun H => (by have := H w he; omega)

end CernyBridge.Standard
