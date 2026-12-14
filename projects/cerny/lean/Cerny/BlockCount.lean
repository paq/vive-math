module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Blocks Contained in Neighborhoods and Total Degree

Treat each fiber of the surjection π as a block. When the neighborhood of a vertex q
contains an entire block whose target lies outside Γ (π q), count it as an exception.
Bound the total number of ordered edges using each block's size minus 1.
-/

@[expose] public section

namespace CernyBlockCount

open Finset

variable {Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
variable {π : Q → X} {G : Q → Finset Q} {Γ : X → Finset X} {d k : ℕ}

def block (π : Q → X) (x : X) := univ.filter fun q => π q = x

def excess (π : Q → X) (x : X) := (block π x).card - 1

/-- Indices of blocks outside Γ (π q) whose every vertex is adjacent to q. -/
def exceptions (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) (q : Q) :=
  univ.filter fun y => y ∉ Γ (π q) ∧ block π y ⊆ G q

/-- Number of ordered edges from block x to block y. -/
def between (π : Q → X) (G : Q → Finset Q) (x y : X) :=
  ∑ q ∈ block π x, (block π y ∩ G q).card

def flag {V : Type*} [DecidableEq V] (S : Finset V) (v : V) : ℕ := if v ∈ S then 1 else 0

/-- Number of vertices in block x for which y is an exception. -/
def faults (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) (x y : X) :=
  ∑ q ∈ block π x, flag (exceptions π G Γ q) y

omit [Fintype X] [DecidableEq Q] in
@[simp] theorem mem_block {q : Q} {x : X} : q ∈ block π x ↔ π q = x := by
  simp [block]

@[simp] theorem mem_exceptions {q : Q} {y : X} :
    y ∈ exceptions π G Γ q ↔ y ∉ Γ (π q) ∧ block π y ⊆ G q := by
  simp [exceptions]

omit [Fintype X] [DecidableEq Q] in
theorem card_block (onto : Function.Surjective π) (x : X) :
    (block π x).card = excess π x + 1 := by
  obtain ⟨q,hq⟩ := onto x
  exact (Nat.sub_add_cancel (card_pos.mpr ⟨q, mem_block.mpr hq⟩)).symm

omit [DecidableEq Q] in
theorem sum_block (π : Q → X) (f : Q → ℕ) :
    ∑ x, ∑ q ∈ block π x, f q = ∑ q, f q := sum_fiberwise univ π f

omit [DecidableEq Q] in
theorem sum_excess (onto : Function.Surjective π) :
    ∑ x, excess π x = Fintype.card Q - Fintype.card X := by
  have h := sum_block π (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, card_block onto] at h
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, card_univ] at h
  omega

theorem sum_flag {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ v, flag S v = S.card := by
  unfold flag
  rw [← sum_filter]
  simp

theorem card_inter_flag {V : Type*} [DecidableEq V] (S T : Finset V) :
    (S ∩ T).card = ∑ v ∈ S, flag T v := by
  unfold flag
  rw [← sum_filter, filter_mem_eq_inter]
  simp

theorem sum_inter (π : Q → X) (S : Finset Q) :
    ∑ y, (block π y ∩ S).card = S.card := by
  simp_rw [card_inter_flag]
  rw [sum_block, sum_flag]

omit [Fintype X] in
theorem between_symm (sym : ∀ q r, r ∈ G q ↔ q ∈ G r) (π : Q → X) (x y : X) :
    between π G x y = between π G y x := by
  simp_rw [between, card_inter_flag]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro q _
  simp only [flag, sym q r]

theorem sum_between (π : Q → X) (G : Q → Finset Q) :
    ∑ x, ∑ y, between π G x y = ∑ q, (G q).card := by
  rw [← sum_block π (fun q => (G q).card)]
  apply sum_congr rfl
  intro x _
  unfold between
  rw [sum_comm]
  simp_rw [sum_inter]

theorem sum_faults (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) :
    ∑ x, ∑ y, faults π G Γ x y = ∑ q, (exceptions π G Γ q).card := by
  rw [← sum_block π (fun q => (exceptions π G Γ q).card)]
  apply sum_congr rfl
  intro x _
  unfold faults
  rw [sum_comm]
  simp_rw [sum_flag]

/-- Unless a neighborhood contains an entire block, the excess size directly gives an upper bound. -/
theorem row (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) (q : Q) (y : X) :
    (block π y ∩ G q).card ≤
      excess π y + flag (Γ (π q)) y + flag (exceptions π G Γ q) y := by
  have sub : block π y ∩ G q ⊆ block π y := inter_subset_left
  have le := card_le_card sub
  unfold excess
  by_cases hl : (block π y ∩ G q).card < (block π y).card
  · omega
  have full : block π y ⊆ G q := by
    rw [← eq_of_subset_of_card_le sub (not_lt.mp hl)]
    exact inter_subset_right
  by_cases h : y ∈ Γ (π q)
  · rw [show flag (Γ (π q)) y = 1 by simp [flag,h]]
    omega
  · have he : y ∈ exceptions π G Γ q := mem_exceptions.mpr ⟨h,full⟩
    rw [show flag (exceptions π G Γ q) y = 1 by simp [flag,he]]
    omega

/-- Counting per vertex, the degree is at most the sum of block excesses plus both kinds of exceptions. -/
theorem degree_le (onto : Function.Surjective π) (q : Q)
    (deg : (Γ (π q)).card ≤ d) (bad : (exceptions π G Γ q).card ≤ k) :
    (G q).card ≤ Fintype.card Q - Fintype.card X + d + k := by
  have h := sum_le_sum (s := univ) fun y _ => row π G Γ q y
  rw [sum_inter, sum_add_distrib, sum_add_distrib, sum_excess onto, sum_flag, sum_flag] at h
  omega

theorem total_degree_le (onto : Function.Surjective π)
    (deg : ∀ x, (Γ x).card ≤ d) (bad : ∀ q, (exceptions π G Γ q).card ≤ k) :
    ∑ q, (G q).card ≤ Fintype.card Q * (Fintype.card Q - Fintype.card X + d + k) := by
  have h := sum_le_sum (s := univ) fun q _ => degree_le onto q (deg _) (bad q)
  simpa only [sum_const, Nat.nsmul_eq_mul, card_univ] using h

/-- Sum the rows over all vertices in block x. -/
theorem between_row (onto : Function.Surjective π) (G : Q → Finset Q)
    (Γ : X → Finset X) (x y : X) :
    between π G x y ≤ (excess π x + 1) * (excess π y + flag (Γ x) y) + faults π G Γ x y := by
  have h := sum_le_sum (s := block π x) (f := fun q => (block π y ∩ G q).card)
    (g := fun q => excess π y + flag (Γ x) y + flag (exceptions π G Γ q) y)
    (fun q hq => by simpa only [mem_block.mp hq] using row π G Γ q y)
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_block onto] at h
  exact h

/-- a and b are the excesses of two blocks. If a > 0, use (a+1)b ≤ 2ab.
If a = 0, split on whether the reverse target belongs to Γ. -/
theorem combine_rows {e a b u v f g : ℕ} (forward : e ≤ (a+1)*(b+u)+f)
    (backward : e ≤ (b+1)*(a+v)+g) :
    e ≤ 2*a*b + (a+1)*u + b*v + f + g := by
  by_cases ha : a = 0
  · subst a
    by_cases hv : v = 0
    · simp [hv] at backward
      omega
    · have hb := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hv)
      simp only [zero_add, mul_zero, zero_mul, one_mul] at forward ⊢
      omega
  · have hb := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
    nlinarith only [forward, hb, Nat.zero_le (b*v), Nat.zero_le g]

/-- Use upper bounds in both directions; the same estimate holds when x = y. -/
theorem between_le (onto : Function.Surjective π) (sym : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (Γ : X → Finset X) (x y : X) :
    between π G x y ≤ 2 * excess π x * excess π y +
      (excess π x + 1) * flag (Γ x) y + excess π y * flag (Γ y) x +
      faults π G Γ x y + faults π G Γ y x := by
  apply combine_rows (between_row onto G Γ x y)
  rw [between_symm sym π]
  exact between_row onto G Γ y x

theorem sum_weight (w : X → ℕ) (Γ : X → Finset X) :
    ∑ x, ∑ y, w x * flag (Γ x) y = ∑ x, w x * (Γ x).card := by
  simp_rw [← mul_sum, sum_flag]

omit [DecidableEq Q] in
theorem sum_product (onto : Function.Surjective π) :
    ∑ x, ∑ y, 2 * excess π x * excess π y =
      2 * (Fintype.card Q - Fintype.card X)^2 := by
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum, sum_excess onto]
  ring

theorem sum_exceptions_le (bad : ∀ q, (exceptions π G Γ q).card ≤ k) :
    ∑ q, (exceptions π G Γ q).card ≤ Fintype.card Q * k := by
  simpa only [sum_const, Nat.nsmul_eq_mul, card_univ] using
    (sum_le_sum (s := univ) fun q _ => bad q)

/-- Upper bound on total degree keeping each block's Γ-degree and each vertex's exception count. -/
theorem weighted (onto : Function.Surjective π) (sym : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (Γ : X → Finset X) :
    ∑ q, (G q).card ≤ 2 * (Fintype.card Q - Fintype.card X)^2 +
      (∑ x, (2 * excess π x + 1) * (Γ x).card) + 2 * ∑ q, (exceptions π G Γ q).card := by
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => between_le onto sym Γ x y
  simp only [sum_add_distrib] at h
  have hw : ∑ x, ∑ y, excess π y * flag (Γ y) x =
      ∑ y, ∑ x, excess π y * flag (Γ y) x := sum_comm
  have hf : ∑ x, ∑ y, faults π G Γ y x = ∑ y, ∑ x, faults π G Γ y x := sum_comm
  rw [sum_between, sum_product onto, hw, hf, sum_weight (fun x => excess π x + 1),
    sum_weight (excess π), sum_faults] at h
  have he : ∑ x, (2 * excess π x + 1) * (Γ x).card =
      (∑ x, (excess π x + 1) * (Γ x).card) + ∑ x, excess π x * (Γ x).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  omega

/-- With n = |Q|, m = |X|, and c = n − m, the number of ordered edges is at most
2c² + (m + 2c)d + 2nk. Neither symmetry of Γ nor exclusion of self-loops is needed. -/
theorem ordered_edges (onto : Function.Surjective π) (sym : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (deg : ∀ x, (Γ x).card ≤ d) (bad : ∀ q, (exceptions π G Γ q).card ≤ k) :
    ∑ q, (G q).card ≤ 2 * (Fintype.card Q - Fintype.card X)^2 +
      (Fintype.card X + 2 * (Fintype.card Q - Fintype.card X)) * d +
      2 * Fintype.card Q * k := by
  have hd : ∑ x, (2 * excess π x + 1) * (Γ x).card ≤
      (Fintype.card X + 2 * (Fintype.card Q - Fintype.card X)) * d := by
    calc
      _ ≤ ∑ x, (2 * excess π x + 1) * d :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _ (deg x)
      _ = _ := by
        rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_excess onto,
          sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, add_comm]
  nlinarith only [weighted onto sym Γ, hd, sum_exceptions_le bad]

end CernyBlockCount
