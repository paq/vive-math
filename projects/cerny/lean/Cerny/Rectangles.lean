module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

/-!
# Sequences of rectangles and pairs avoiding subsequent points

Construct rational-valued functions vanishing outside each rectangle. Evaluating at the designated points
yields a triangular matrix, bounding the sequence length by the number of spanning monomials.
-/

@[expose] public section

namespace CernyRectangles

open Finset Submodule

variable {n d l r : ℕ} {X I : Type*}

/-- Functions that are nonzero on the diagonal and vanish at later points are linearly independent. -/
theorem independent (p : Fin n → X) (v : Fin n → X → ℚ)
    (diag : ∀ i, v i (p i) ≠ 0) (later : ∀ i j, i < j → v i (p j) = 0) :
    LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  by_contra hk
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let j := S.max' hs
  have hj := (mem_filter.mp (show j ∈ S from max'_mem S hs)).2
  have eq : ∑ i, c i * v i (p j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc (p j)
  rw [sum_eq_single j] at eq
  · exact mul_ne_zero hj (diag j) eq
  · intro i _ hij
    by_cases h : c i = 0
    · rw [h, zero_mul]
    have hi : i ≤ j := le_max' S i (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [later i j (lt_of_le_of_ne hi hij), mul_zero]
  · simp

theorem triangular_bound [Fintype I] (p : Fin n → X) (v : Fin n → X → ℚ) (basis : I → X → ℚ)
    (diag : ∀ i, v i (p i) ≠ 0) (later : ∀ i j, i < j → v i (p j) = 0)
    (in_span : ∀ i, v i ∈ span ℚ (Set.range basis)) : n ≤ Fintype.card I := by
  have hi := independent p v diag later
  have sub : span ℚ (Set.range v) ≤ span ℚ (Set.range basis) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact in_span i
  let _ := Module.Finite.span_of_finite ℚ (Set.finite_range basis)
  calc
    n = Module.finrank ℚ (span ℚ (Set.range v)) := by rw [finrank_span_eq_card hi, Fintype.card_fin]
    _ ≤ Module.finrank ℚ (span ℚ (Set.range basis)) := Submodule.finrank_mono sub
    _ ≤ Fintype.card I := finrank_range_le_card basis

/-- Represent each point by a distinct rational number. -/
noncomputable def label [Fintype X] (x : X) : ℚ := ((Fintype.equivFin X x).val : ℚ)

theorem label_injective [Fintype X] : Function.Injective (label : X → ℚ) := by
  intro x y h
  apply (Fintype.equivFin X).injective
  exact Fin.ext (Nat.cast_injective (R := ℚ) h)

/-- Function vanishing at each point of D and nowhere else. -/
noncomputable def avoid [Fintype X] (D : Finset X) (x : X) : ℚ :=
  ∏ z ∈ D, (label x - label z)

theorem avoid_ne_zero [Fintype X] {D : Finset X} {x : X} (hx : x ∉ D) :
    avoid D x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hz => sub_ne_zero.mpr fun he =>
    hx ((label_injective he).symm ▸ hz)

theorem avoid_zero [Fintype X] {D : Finset X} {x : X} (hx : x ∈ D) :
    avoid D x = 0 :=
  prod_eq_zero hx (sub_self _)

/-- Exponents usable when clearing the complement of a rectangle along its two sides. -/
def exponents (l r d : ℕ) : Finset (ℕ × ℕ) :=
  (range l ×ˢ range r).filter fun u => u.1 + u.2 ≤ d

theorem mem_exponents {a b : ℕ} :
    (a,b) ∈ exponents l r d ↔ (a < l ∧ b < r) ∧ a + b ≤ d := by
  simp [exponents]

variable {L R : Type*} [Fintype L] [Fintype R]

noncomputable def mono (a b : ℕ) (z : L × R) : ℚ :=
  label z.1 ^ a * label z.2 ^ b

noncomputable def rectBasis (l r d : ℕ) (u : exponents l r d) : L × R → ℚ :=
  mono u.val.1 u.val.2

noncomputable def rectTerm (D : Finset L) (E : Finset R) (a b : ℕ) (z : L × R) : ℚ :=
  mono a b z * avoid D z.1 * avoid E z.2

/-- Expand factors one by one; a, b record the exponents of the monomial already extracted. -/
theorem rect_mem (D : Finset L) (E : Finset R) (a b : ℕ)
    (hl : a + D.card < l) (hr : b + E.card < r) (hd : a + D.card + b + E.card ≤ d) :
    rectTerm D E a b ∈ span ℚ (Set.range (rectBasis (L := L) (R := R) l r d)) := by
  classical
  let W := span ℚ (Set.range (rectBasis (L := L) (R := R) l r d))
  induction D using Finset.induction_on generalizing a with
  | empty =>
    simp only [card_empty, Nat.add_zero] at hl hd
    induction E using Finset.induction_on generalizing b with
    | empty =>
      simp only [card_empty, Nat.add_zero] at hr hd
      apply subset_span
      refine ⟨⟨(a,b), mem_exponents.mpr ⟨⟨hl,hr⟩, hd⟩⟩, ?_⟩
      funext z
      simp [rectBasis, rectTerm, avoid]
    | @insert x E hx ih =>
      rw [card_insert_of_notMem hx] at hr hd
      have h1 := ih (b+1) (by omega) (by omega)
      have h2 := ih b (by omega) (by omega)
      have he : rectTerm (∅ : Finset L) (insert x E) a b =
          rectTerm ∅ E a (b+1) - label x • rectTerm ∅ E a b := by
        funext z
        simp only [rectTerm, mono, avoid, prod_insert hx, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, pow_succ]
        ring
      rw [he]
      exact W.sub_mem h1 (W.smul_mem _ h2)
  | @insert x D hx ih =>
    rw [card_insert_of_notMem hx] at hl hd
    have h1 := ih (a+1) (by omega) (by omega)
    have h2 := ih a (by omega) (by omega)
    have he : rectTerm (insert x D) E a b =
        rectTerm D E (a+1) b - label x • rectTerm D E a b := by
      funext z
      simp only [rectTerm, mono, avoid, prod_insert hx, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, pow_succ]
      ring
    rw [he]
    exact W.sub_mem h1 (W.smul_mem _ h2)

/-- Bipartite Frankl–Pin bound, with no restriction on the number of subsequent points outside A i × B i. -/
theorem rectangles [DecidableEq L] [DecidableEq R] (x : Fin n → L) (y : Fin n → R)
    (A : Fin n → Finset L) (B : Fin n → Finset R)
    (inside : ∀ i, x i ∈ A i ∧ y i ∈ B i)
    (later : ∀ i j, i < j → x j ∉ A i ∨ y j ∉ B i)
    (budget : ∀ i, (A i)ᶜ.card + (B i)ᶜ.card ≤ d) :
    n ≤ (exponents (Fintype.card L) (Fintype.card R) d).card := by
  let D i := (A i)ᶜ
  let E i := (B i)ᶜ
  have dx (i) : x i ∉ D i := fun h => (mem_compl.mp h) (inside i).1
  have ey (i) : y i ∉ E i := fun h => (mem_compl.mp h) (inside i).2
  rw [← Fintype.card_coe]
  refine triangular_bound (fun i => (x i, y i)) (fun i => rectTerm (D i) (E i) 0 0)
    (rectBasis _ _ _) ?_ ?_ ?_
  · intro i
    simpa [rectTerm, mono] using mul_ne_zero (avoid_ne_zero (dx i)) (avoid_ne_zero (ey i))
  · intro i j h
    rcases later i j h with hx | hy
    · have he := avoid_zero (show x j ∈ D i from mem_compl.mpr hx)
      simp [rectTerm, he]
    · have he := avoid_zero (show y j ∈ E i from mem_compl.mpr hy)
      simp [rectTerm, he]
  · intro i
    apply rect_mem
    · simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ (D i))).mpr
        ⟨x i, mem_univ _, dx i⟩)
    · simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ (E i))).mpr
        ⟨y i, mem_univ _, ey i⟩)
    · simpa [D, E] using budget i

/-! ## Representation via binomial coefficients -/

/-- Pairs with 0 ≤ a < b < k: choose b first, then a. -/
def triangle (k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range k).sigma fun b => range b

theorem card_triangle (k : ℕ) : (triangle k).card = k.choose 2 := by
  rw [triangle, card_sigma]
  simp only [card_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.add_comm]

/-- If both side lengths of the rectangle are at most d+1, the excluded exponents form a single upper-right triangle. -/
theorem card_exponents (hl : l ≤ d+1) (hr : r ≤ d+1) :
    (exponents l r d).card + (l+r-(d+1)).choose 2 = l*r := by
  let bad := (range l ×ˢ range r).filter fun u => ¬ u.1 + u.2 ≤ d
  have hbad : (triangle (l+r-(d+1))).card = bad.card := by
    apply card_bij (fun u _ => (l-1-u.2, r-(u.1-u.2)))
    · rintro ⟨b, a⟩ hu
      simp [triangle] at hu
      simp only [bad, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨b,a⟩ ha ⟨e,c⟩ hc eq
      simp [triangle] at ha hc
      simp only [Prod.mk.injEq] at eq
      have eb : b = e := by omega
      have ea : a = c := by omega
      subst e c
      rfl
    · rintro ⟨x, y⟩ h
      simp only [bad, mem_filter, mem_product, mem_range] at h
      refine ⟨⟨l+r-1-x-y, l-1-x⟩, ?_, ?_⟩
      · simp [triangle]; omega
      · simp only [Prod.mk.injEq]; omega
  rw [← card_triangle, hbad]
  unfold exponents bad
  rw [card_filter_add_card_filter_not, card_product, card_range, card_range]

/-- Even for longer sides, each variable's exponent does not exceed d, so we can cap at d+1. -/
theorem card_exponents_all (l r d : ℕ) :
    let u := min l (d+1)
    let v := min r (d+1)
    (exponents l r d).card + (u+v-(d+1)).choose 2 = u*v := by
  have eq : exponents l r d = exponents (min l (d+1)) (min r (d+1)) d := by
    ext ⟨a,b⟩
    rw [mem_exponents, mem_exponents]
    omega
  rw [eq]
  exact card_exponents (min_le_right _ _) (min_le_right _ _)

/-- Rectangle bound written in terms of the size of the upper-right triangle. -/
theorem rectangles_choose [DecidableEq L] [DecidableEq R] (x : Fin n → L) (y : Fin n → R)
    (A : Fin n → Finset L) (B : Fin n → Finset R)
    (inside : ∀ i, x i ∈ A i ∧ y i ∈ B i)
    (later : ∀ i j, i < j → x j ∉ A i ∨ y j ∉ B i)
    (budget : ∀ i, (A i)ᶜ.card + (B i)ᶜ.card ≤ d)
    (hl : Fintype.card L ≤ d+1) (hr : Fintype.card R ≤ d+1) :
    n + (Fintype.card L + Fintype.card R - (d+1)).choose 2 ≤ Fintype.card L * Fintype.card R :=
  (Nat.add_le_add_right (rectangles x y A B inside later budget) _).trans_eq (card_exponents hl hr)

/-! ## Standard pair version -/

variable [Fintype X]

/-- Difference of monomials that changes sign upon swapping x and y. -/
noncomputable def alt (a b : ℕ) (z : X × X) : ℚ := mono a b z - mono b a z

noncomputable def pairBasis (d : ℕ) (u : triangle (d+2)) : X × X → ℚ :=
  alt u.val.2 u.val.1

noncomputable def pairTerm (D : Finset X) (a b : ℕ) (z : X × X) : ℚ :=
  alt a b z * avoid D z.1 * avoid D z.2

/-- Removing one point increases the degree in each variable by at most 1. -/
theorem pair_mem (D : Finset X) (a b : ℕ) (hab : a ≤ b) (hd : b + D.card < d+2) :
    pairTerm D a b ∈ span ℚ (Set.range (pairBasis (X := X) d)) := by
  classical
  let W := span ℚ (Set.range (pairBasis (X := X) d))
  induction D using Finset.induction_on generalizing a b with
  | empty =>
    by_cases h : a = b
    · subst b
      have hz : pairTerm (∅ : Finset X) a a = 0 := by funext z; simp [pairTerm, alt]
      rw [hz]; exact W.zero_mem
    apply subset_span
    refine ⟨⟨⟨b,a⟩, by simp [triangle]; simp at hd; omega⟩, ?_⟩
    funext z
    simp [pairTerm, pairBasis, avoid]
  | @insert x D hx ih =>
    by_cases h : a = b
    · subst b
      have hz : pairTerm (insert x D) a a = 0 := by funext z; simp [pairTerm, alt]
      rw [hz]; exact W.zero_mem
    rw [card_insert_of_notMem hx] at hd
    have h1 := ih (a+1) (b+1) (by omega) (by omega)
    have h2 := ih (a+1) b (by omega) (by omega)
    have h3 := ih a (b+1) (by omega) (by omega)
    have h4 := ih a b hab (by omega)
    have he : pairTerm (insert x D) a b =
        pairTerm D (a+1) (b+1) - label x • (pairTerm D (a+1) b + pairTerm D a (b+1)) +
          (label x)^2 • pairTerm D a b := by
      funext z
      simp only [pairTerm, alt, mono, avoid, prod_insert hx, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    rw [he]
    exact W.add_mem (W.sub_mem h1 (W.smul_mem _ (W.add_mem h2 h3))) (W.smul_mem _ h4)

/-- The two distinct points chosen at each step belong to their own set.
Frankl–Pin upper bound when at least one point of every subsequent pair lies outside. -/
theorem pairs [DecidableEq X] (x y : Fin n → X) (A : Fin n → Finset X)
    (distinct : ∀ i, x i ≠ y i) (inside : ∀ i, x i ∈ A i ∧ y i ∈ A i)
    (later : ∀ i j, i < j → x j ∉ A i ∨ y j ∉ A i)
    (budget : ∀ i, (A i)ᶜ.card ≤ d) :
    n ≤ (d+2).choose 2 := by
  let D i := (A i)ᶜ
  have dx (i) : x i ∉ D i := fun h => (mem_compl.mp h) (inside i).1
  have dy (i) : y i ∉ D i := fun h => (mem_compl.mp h) (inside i).2
  rw [← card_triangle, ← Fintype.card_coe]
  refine triangular_bound (fun i => (x i, y i)) (fun i => pairTerm (D i) 0 1)
    (pairBasis _) ?_ ?_ ?_
  · intro i
    have hn : label (y i) - label (x i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => distinct i (label_injective h.symm))
    simpa [pairTerm, alt, mono] using
      mul_ne_zero (mul_ne_zero hn (avoid_ne_zero (dx i))) (avoid_ne_zero (dy i))
  · intro i j h
    rcases later i j h with hx | hy
    · have he := avoid_zero (show x j ∈ D i from mem_compl.mpr hx)
      simp [pairTerm, he]
    · have he := avoid_zero (show y j ∈ D i from mem_compl.mpr hy)
      simp [pairTerm, he]
  · intro i
    have hi : (D i).card ≤ d := budget i
    exact pair_mem _ _ _ (by decide) (by omega)

/-! ## Sharpness

Order the exponent set itself in reverse lexicographic order.
The rectangle with each point at its lower-left corner contains no later points.
-/

theorem rectangles_sharp (l r d : ℕ) :
    ∃ (x : Fin (exponents l r d).card → Fin l) (y : Fin (exponents l r d).card → Fin r)
      (A : Fin (exponents l r d).card → Finset (Fin l))
      (B : Fin (exponents l r d).card → Finset (Fin r)),
      (∀ i, x i ∈ A i ∧ y i ∈ B i) ∧
      (∀ i j, i < j → x j ∉ A i ∨ y j ∉ B i) ∧
      (∀ i, (A i)ᶜ.card + (B i)ᶜ.card ≤ d) := by
  let key : (ℕ × ℕ) ≃ (Lex (ℕ × ℕ))ᵒᵈ := toLex.trans OrderDual.toDual
  let U := (exponents l r d).map key.toEmbedding
  let seq := U.orderEmbOfFin (k := (exponents l r d).card) (by simp [U])
  let q i := key.symm (seq i)
  have hq (i) : ((q i).1 < l ∧ (q i).2 < r) ∧ (q i).1 + (q i).2 ≤ d := by
    have hu : seq i ∈ U := orderEmbOfFin_mem _ _ _
    obtain ⟨⟨a,b⟩, h, he⟩ := mem_map.mp hu
    have eq : q i = (a,b) := by
      change key (a,b) = seq i at he
      exact key.symm_apply_eq.mpr he.symm
    rw [eq]
    exact mem_exponents.mp h
  let x i : Fin l := ⟨(q i).1, (hq i).1.1⟩
  let y i : Fin r := ⟨(q i).2, (hq i).1.2⟩
  refine ⟨x, y, fun i => Ici (x i), fun i => Ici (y i), fun i => by simp, ?_, ?_⟩
  · intro i j hij
    have hlt : toLex (q j) < toLex (q i) := seq.strictMono hij
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with hx | ⟨-, hy⟩
    · exact .inl (fun h => (show x j < x i from hx).not_ge (mem_Ici.mp h))
    · exact .inr (fun h => (show y j < y i from hy).not_ge (mem_Ici.mp h))
  · intro i
    rw [card_compl, card_compl, Fintype.card_fin, Fintype.card_fin, Fin.card_Ici, Fin.card_Ici,
      Nat.sub_sub_self (x i).isLt.le, Nat.sub_sub_self (y i).isLt.le]
    exact (hq i).2

end CernyRectangles
