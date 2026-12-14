module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Function.Iterate

/-!
# Preimages Along a Chain and Exiting the Boundary

Index the chain from 0. Taking the same preimage i times brings membership at position i to the start.
When the cyclic part is empty, send the first member to the start; when full, send the first non-member.
In the next step, the cyclic part becomes D and its complement, respectively.
-/

@[expose] public section

namespace CernyBridge

structure ExitRule (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) [NeZero k] where
  D : Finset R
  ord : Equiv.Perm (Fin k)
  f : (Finset R × Finset (Fin k)) → Finset R × Finset (Fin k)
  shift : ∀ S (i j : Fin k), j.val = i.val + 1 → (ord i ∈ (f S).2 ↔ ord j ∈ S.2)
  lo : ∀ S, S.1 = ∅ → (f S).1 = (if ord 0 ∈ S.2 then D else ∅)
  hi : ∀ S, S.1 = Finset.univ →
    (f S).1 = (if ord 0 ∈ S.2 then Finset.univ else Finset.univ \ D)

variable {k : ℕ}

/-- At least one of the first |T| + 1 vertices lies outside T. -/
private theorem outside (ord : Equiv.Perm (Fin k)) (T : Finset (Fin k)) (hT : T.card < k) :
    ∃ i : Fin k, i.val ≤ T.card ∧ ord i ∉ T := by
  by_contra h
  have hmem (i : Fin (T.card + 1)) : ord (Fin.castLE hT i) ∈ T := by
    by_contra hn
    exact h ⟨_, Nat.le_of_lt_succ i.isLt, hn⟩
  let g : Fin (T.card + 1) → ↥T := fun i => ⟨_, hmem i⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Fin.castLE_injective hT (ord.injective (congrArg Subtype.val h))
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  omega

variable {R : Type} [Fintype R] [DecidableEq R] [NeZero k]

private theorem ExitRule.reach (C : ExitRule R k) (w : Finset R × Finset (Fin k) → ℕ)
    (start finish : Finset R) (test : Prop → Prop)
    (hw : ∀ S, S.1 = start → w (C.f S) = w S)
    (hgo : ∀ S, S.1 = start → test (C.ord 0 ∈ S.2) → (C.f S).1 = finish)
    (hstay : ∀ S, S.1 = start → ¬test (C.ord 0 ∈ S.2) → (C.f S).1 = start)
    (S : Finset R × Finset (Fin k)) (hp : S.1 = start)
    (i : Fin k) (hi : test (C.ord i ∈ S.2)) :
    ∃ j : ℕ, j ≤ i.val + 1 ∧ (C.f^[j] S).1 = finish ∧ w (C.f^[j] S) = w S := by
  induction hn : i.val generalizing S i with
  | zero =>
    have hz : i = 0 := Fin.ext hn
    subst i
    exact ⟨1, le_rfl, hgo S hp hi, hw S hp⟩
  | succ n ih =>
    by_cases h : test (C.ord 0 ∈ S.2)
    · exact ⟨1, by omega, hgo S hp h, hw S hp⟩
    let u : Fin k := ⟨n, by omega⟩
    have hu : test (C.ord u ∈ (C.f S).2) := by
      rw [C.shift S u i hn]
      exact hi
    obtain ⟨j, hj, he, hc⟩ := ih (C.f S) (hstay S hp h) u hu rfl
    refine ⟨j + 1, by omega, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, he]
    · rw [Function.iterate_succ_apply, hc, hw S hp]

theorem ExitRule.low (C : ExitRule R k) (w : Finset R × Finset (Fin k) → ℕ)
    (hw : ∀ S, S.1 = ∅ → w (C.f S) = w S)
    (S : Finset R × Finset (Fin k)) (hp : S.1 = ∅) (ht : 0 < S.2.card) :
    ∃ j : ℕ, j ≤ k - S.2.card + 1 ∧ (C.f^[j] S).1 = C.D ∧ w (C.f^[j] S) = w S := by
  have hc : S.2ᶜ.card = k - S.2.card := by rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨i, hi, hmem⟩ := outside C.ord S.2ᶜ (by have := NeZero.ne k; omega)
  have hi' : C.ord i ∈ S.2 := by simpa only [Finset.mem_compl, not_not] using hmem
  obtain ⟨j, hj, he, hw'⟩ := C.reach w ∅ C.D (fun p => p) hw
    (fun U h h0 => by rw [C.lo U h, ite_eq_left h0])
    (fun U h h0 => by rw [C.lo U h, ite_eq_right h0]) S hp i hi'
  exact ⟨j, by omega, he, hw'⟩

theorem ExitRule.high (C : ExitRule R k) (w : Finset R × Finset (Fin k) → ℕ)
    (hw : ∀ S, S.1 = Finset.univ → w (C.f S) = w S)
    (S : Finset R × Finset (Fin k)) (hp : S.1 = Finset.univ) (ht : S.2.card < k)
    (hlast : C.ord ⟨k - 1, by have := NeZero.ne k; omega⟩ ∈ S.2) :
    ∃ j : ℕ, j ≤ S.2.card ∧ (C.f^[j] S).1 = Finset.univ \ C.D ∧ w (C.f^[j] S) = w S := by
  let last : Fin k := ⟨k - 1, by have := NeZero.ne k; omega⟩
  have hc : (S.2.erase (C.ord last)).card = S.2.card - 1 := Finset.card_erase_of_mem hlast
  have ht' : 0 < S.2.card := Finset.card_pos.mpr ⟨_, hlast⟩
  obtain ⟨i, hi, hmiss⟩ := outside C.ord (S.2.erase (C.ord last)) (by omega)
  have hv : last.val = k - 1 := rfl
  have hne : C.ord i ≠ C.ord last := C.ord.injective.ne (by omega)
  have hi' : C.ord i ∉ S.2 := fun h => hmiss (Finset.mem_erase.mpr ⟨hne, h⟩)
  obtain ⟨j, hj, he, hw'⟩ := C.reach w Finset.univ (Finset.univ \ C.D) Not hw
    (fun U h h0 => by rw [C.hi U h, ite_eq_right h0])
    (fun U h h0 => by rw [C.hi U h, ite_eq_left (not_not.mp h0)]) S hp i hi'
  exact ⟨j, by omega, he, hw'⟩

end CernyBridge
