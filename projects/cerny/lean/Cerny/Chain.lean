module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Computability.DFA
public import Cerny.Exit

/-!
# Preimages of Maps Through a Chain

Let R be the cyclic part and Fin k the k external vertices. The map for B is built from two permutations.
The two vertices that would map to s and r under the permutation on R are sent to the start of the chain,
and the end of the chain maps to s. No vertex maps to r.
-/

@[expose] public section

namespace CernyBridge
open Finset Sum

abbrev Parts (R : Type) (k : ℕ) := Finset R × Finset (Fin k)

variable {R : Type} {k : ℕ}

def weight (S : Parts R k) : ℕ := S.1.card + 2 * S.2.card

variable [Fintype R] [DecidableEq R]

def pull (f : R ⊕ Fin k → R ⊕ Fin k) (S : Parts R k) : Parts R k :=
  (univ.filter fun x => f (inl x) ∈ S.1.disjSum S.2,
   univ.filter fun z => f (inr z) ∈ S.1.disjSum S.2)

theorem mem_pull (f : R ⊕ Fin k → R ⊕ Fin k) (S : Parts R k) (x : R ⊕ Fin k) :
    x ∈ (pull f S).1.disjSum (pull f S).2 ↔ f x ∈ S.1.disjSum S.2 := by
  cases x <;> simp [pull]

private theorem sum_mark (P : Finset R) :
    (∑ x : R, if x ∈ P then 1 else 0) = P.card := by
  rw [← sum_filter]
  simp

theorem sum_perm (σ : Equiv.Perm R) (P : Finset R) :
    (∑ x : R, if σ x ∈ P then 1 else 0) = P.card :=
  (Equiv.sum_comp σ (fun x => if x ∈ P then (1 : ℕ) else 0)).trans (sum_mark P)

structure Chain (R : Type) (k : ℕ) where
  s : R
  r : R
  ne : s ≠ r
  base : Equiv.Perm R
  ord : Equiv.Perm (Fin k)

namespace Chain

variable (C : Chain R k)

def D : Finset R := {C.base.symm C.s, C.base.symm C.r}

omit [Fintype R] in
theorem D_card : C.D.card = 2 :=
  Finset.card_pair (fun h => C.ne (C.base.symm.injective h))

variable [NeZero k]

def last : Fin k := C.ord ⟨k-1, by have := NeZero.pos k; omega⟩

def nextZ : Equiv.Perm (Fin k) :=
  (C.ord.symm.trans (Equiv.addRight 1)).trans C.ord

omit [Fintype R] [DecidableEq R] in
theorem nextZ_last : C.nextZ C.last = C.ord 0 := by
  unfold nextZ last
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
  congr 1
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.last_add_one n

def act : R ⊕ Fin k → R ⊕ Fin k
  | inl x => if x ∈ C.D then inr (C.ord 0) else inl (C.base x)
  | inr z => if z = C.last then inl C.s else inr (C.nextZ z)

def back (S : Parts R k) := pull C.act S

theorem mem_left (S : Parts R k) (x : R) :
    x ∈ (C.back S).1 ↔ if x ∈ C.D then C.ord 0 ∈ S.2 else C.base x ∈ S.1 := by
  simp only [back, pull, mem_filter, mem_univ, true_and]
  by_cases h : x ∈ C.D <;> simp [act, h]

theorem mem_right (S : Parts R k) (z : Fin k) :
    z ∈ (C.back S).2 ↔ if z = C.last then C.s ∈ S.1 else C.nextZ z ∈ S.2 := by
  simp only [back, pull, mem_filter, mem_univ, true_and]
  by_cases h : z = C.last <;> simp [act, h]

theorem last_mem (S : Parts R k) : C.last ∈ (C.back S).2 ↔ C.s ∈ S.1 := by
  simp [mem_right]

theorem left_count (S : Parts R k) :
    (C.back S).1.card + (if C.s ∈ S.1 then 1 else 0) + (if C.r ∈ S.1 then 1 else 0) =
      S.1.card + 2 * (if C.ord 0 ∈ S.2 then 1 else 0) := by
  let u : R → ℕ := fun x => if x ∈ S.1 then 1 else 0
  let v : ℕ := if C.ord 0 ∈ S.2 then 1 else 0
  have h (x : R) :
      (if x ∈ (C.back S).1 then 1 else 0) + (if x = C.base.symm C.s then u C.s else 0) +
      (if x = C.base.symm C.r then u C.r else 0) =
      u (C.base x) + (if x = C.base.symm C.s then v else 0) +
        (if x = C.base.symm C.r then v else 0) := by
    by_cases hs : x = C.base.symm C.s
    · subst x
      have ne := C.ne
      simp [mem_left, D, u, v, ne, add_comm]
    by_cases hr : x = C.base.symm C.r
    · subst x
      have ne := Ne.symm C.ne
      simp [mem_left, D, u, v, ne, add_comm]
    simp [mem_left, D, hs, hr, u]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    u, sum_mark, sum_perm] at he
  unfold v at he
  omega

theorem right_count (S : Parts R k) :
    (C.back S).2.card + (if C.ord 0 ∈ S.2 then 1 else 0) =
      S.2.card + (if C.s ∈ S.1 then 1 else 0) := by
  have h (z : Fin k) :
      (if z ∈ (C.back S).2 then 1 else 0) +
      (if z = C.last then (if C.ord 0 ∈ S.2 then 1 else 0) else 0) =
      (if C.nextZ z ∈ S.2 then 1 else 0) +
      (if z = C.last then (if C.s ∈ S.1 then 1 else 0) else 0) := by
    by_cases hz : z = C.last <;> simp [mem_right, hz, nextZ_last, add_comm]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => h z)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_mark, sum_perm] using he

theorem weight_back (S : Parts R k) :
    weight (C.back S) + (if C.r ∈ S.1 then 1 else 0) =
    weight S + (if C.s ∈ S.1 then 1 else 0) := by
  have h₁ := C.left_count S
  have h₂ := C.right_count S
  unfold weight
  omega

/-- Once membership reaches the end of the chain, the cyclic part leaves the empty or full set. -/
def exitRule : ExitRule R k where
  D := C.D
  ord := C.ord
  f := C.back
  shift := by
    intro S i j hij
    have hne : C.ord i ≠ C.last := C.ord.injective.ne (by
      intro hi
      have hk := congrArg Fin.val hi
      simp only at hk
      omega)
    have hnext : i + 1 = j := by
      cases k with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n =>
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega), hij]
    rw [C.mem_right, ite_eq_right hne]
    simp [nextZ, hnext]
  lo := by
    intro S hS
    ext x
    rw [C.mem_left]
    by_cases h : C.ord 0 ∈ S.2 <;> simp [h, hS]
  hi := by
    intro S hS
    ext x
    rw [C.mem_left]
    by_cases h : C.ord 0 ∈ S.2 <;> simp [h, hS]

theorem weight_empty (S : Parts R k) (h : S.1 = ∅) :
    weight (C.back S) = weight S := by
  simpa [h] using C.weight_back S

theorem weight_full (S : Parts R k) (h : S.1 = univ) :
    weight (C.back S) = weight S := by
  simpa [h] using C.weight_back S

theorem start : C.back (∅, {C.ord 0}) = (C.D, ∅) := by
  refine Prod.ext ?_ ?_
  · exact (C.exitRule.lo (∅, {C.ord 0}) rfl).trans (ite_eq_left (mem_singleton_self _))
  · apply Finset.card_eq_zero.mp
    have h := C.right_count (∅, {C.ord 0})
    simpa using h

end Chain

variable {m : ℕ} [NeZero m]

abbrev Core (m k : ℕ) := Parts (ZMod m) k

def spin (a : Equiv.Perm (Fin k)) : ZMod m ⊕ Fin k → ZMod m ⊕ Fin k :=
  Sum.map (· + 1) a

def turn (a : Equiv.Perm (Fin k)) (S : Core m k) := pull (spin a) S

theorem turn_left (a : Equiv.Perm (Fin k)) (S : Core m k) (x : ZMod m) :
    x ∈ (turn a S).1 ↔ x + 1 ∈ S.1 := by
  simpa only [inl_mem_disjSum, turn, spin, Sum.map_inl] using mem_pull (spin a) S (inl x)

theorem turn_right (a : Equiv.Perm (Fin k)) (S : Core m k) (z : Fin k) :
    z ∈ (turn a S).2 ↔ a z ∈ S.2 := by
  simpa only [inr_mem_disjSum, turn, spin, Sum.map_inr] using mem_pull (spin a) S (inr z)

theorem turn_cards (a : Equiv.Perm (Fin k)) (S : Core m k) :
    (turn a S).1.card = S.1.card ∧ (turn a S).2.card = S.2.card := by
  constructor
  · rw [← sum_mark]
    simp_rw [turn_left]
    exact sum_perm (Equiv.addRight 1) S.1
  · rw [← sum_mark]
    simp_rw [turn_right]
    exact sum_perm a S.2

theorem rotated_mem (a : Equiv.Perm (Fin k)) (S : Core m k) (j : ℕ) (x : ZMod m) :
    x ∈ ((turn a)^[j] S).1 ↔ x + (j : ZMod m) ∈ S.1 := by
  induction j generalizing S with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, turn_left, Nat.cast_succ, add_assoc]

theorem rotated_cards (a : Equiv.Perm (Fin k)) (S : Core m k) (j : ℕ) :
    ((turn a)^[j] S).1.card = S.1.card ∧ ((turn a)^[j] S).2.card = S.2.card := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := turn_cards a ((turn a)^[j] S)
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

end CernyBridge
