module

public import Cerny.Edges
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

/-!
# Choosing Two Sets with Few Edges Between Them

Normalize the total size to k². Add a quadratic term to the sum of the two set sizes,
and weight edges between them negatively. Among pairs close to the maximum,
those whose first components have a large intersection nearly coincide in both components.
-/

@[expose] public section

namespace CernyExpansion
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

structure Bounds (G : V → Finset V) (r k d e : ℚ) : Prop where
  pos : 0 < r
  large : 10 ≤ k
  total : mass r (univ : Finset V) = k^2
  sym : ∀ x y, y ∈ G x ↔ x ∈ G y
  degree : ∀ x, d ≤ mass r (G x)
  dense : 10*k ≤ d
  error : 0 ≤ e
  small : e ≤ 1/4
  cost : (2*k^3 + 4*k^2 + k^8)*e ≤ 1/16

def score (G : V → Finset V) (r k : ℚ) (A B : Finset V) : ℚ :=
  k^3 * (mass r A + mass r B) + (mass r A)^2 + (mass r B)^2 - k^6 * links r G A B

def Best (G : V → Finset V) (r k : ℚ) (A B : Finset V) : Prop :=
  ∀ C D : Finset V, 1 ≤ mass r C → 1 ≤ mass r D → score G r k C D ≤ score G r k A B

structure Pair (G : V → Finset V) (r k d : ℚ) (A B : Finset V) : Prop where
  best : Best G r k A B
  orient : mass r A ≤ mass r B
  size : 15*k ≤ mass r A
  excess : k^2 + 18*k ≤ mass r A + mass r B + d
  sparse : links r G A B ≤ 1

/-- f preserves set sizes and out-degrees in the direction used here. -/
structure Nearly (G : V → Finset V) (r e : ℚ) (f : V → V) : Prop where
  loss : ∀ S : Finset V, mass r S ≤ mass r (S.image f) + e
  row : ∀ x B, mass r (G (f x) ∩ B.image f) ≤ mass r (G x ∩ B) + e

variable {G : V → Finset V} {r k d e : ℚ} {A B C D : Finset V} {f : V → V}

omit [DecidableEq V] in
theorem Bounds.max (h : Bounds G r k d e) (S : Finset V) : mass r S ≤ k^2 :=
  (mass_mono h.pos.le <| subset_univ S).trans h.total.le

theorem Bounds.choose (h : Bounds G r k d e) (hA : 1 ≤ mass r A) (hB : 1 ≤ mass r B) :
    ∃ C D, 1 ≤ mass r C ∧ 1 ≤ mass r D ∧ mass r C ≤ mass r D ∧ Best G r k C D := by
  classical
  let pairs := (univ : Finset (Finset V × Finset V)).filter fun p =>
    1 ≤ mass r p.1 ∧ 1 ≤ mass r p.2
  have hp : (A, B) ∈ pairs := mem_filter.mpr ⟨mem_univ _, hA, hB⟩
  obtain ⟨⟨C,D⟩, hm, hs⟩ := exists_max_image pairs
    (fun p => score G r k p.1 p.2) ⟨_, hp⟩
  obtain ⟨hc, hd⟩ := (mem_filter.mp hm).2
  have best : Best G r k C D := fun S T hS hT =>
    hs (S,T) (mem_filter.mpr ⟨mem_univ _, hS, hT⟩)
  rcases le_total (mass r C) (mass r D) with le|le
  · exact ⟨C, D, hc, hd, le, best⟩
  · refine ⟨D, C, hd, hc, le, fun S T hS hT => (best S T hS hT).trans ?_⟩
    unfold score
    rw [links_flip h.sym C D]
    exact le_of_eq (by ring)

private theorem score_bounds {a b z t : ℚ} (hk : 10 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ k^2) (hv : b ≤ k^2)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hs : k^3 * t ≤ k^3 * (a+b) + a^2 + b^2 - k^6*z) :
    z ≤ 1 ∧ t ≤ a+b+2*k := by
  have kp : 0 < k := by linarith
  have u : a^2 ≤ k^4 := by nlinarith [mul_le_mul hu hu ha (sq_nonneg k)]
  have v : b^2 ≤ k^4 := by nlinarith [mul_le_mul hv hv hb (sq_nonneg k)]
  constructor
  · have q : k^6*z ≤ k^6 := by
      have hab := mul_le_mul_of_nonneg_left (add_le_add hu hv) (show 0 ≤ k^3 by positivity)
      have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ k^5 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hk (show 0 ≤ k^4 by positivity)
      linarith only [u, v, hs, hab, h₁, h₂, show 0 ≤ k^3*t by positivity,
        show 0 ≤ k^6 by positivity]
    exact (mul_le_mul_iff_right₀ (show 0 < k^6 by positivity)).mp (by simpa using q)
  · apply (mul_le_mul_iff_right₀ (show 0 < k^3 by positivity)).mp
    linarith only [u, v, hs, show 0 ≤ k^6*z by positivity]

theorem Bounds.extremal (h : Bounds G r k d e) (hA : 1 ≤ mass r A) (hB : 1 ≤ mass r B)
    (empty : links r G A B = 0)
    (big : k^2 + 20*k < mass r A + mass r B + d) :
    ∃ C D, Pair G r k d C D := by
  obtain ⟨C, D, hc, hd, le, best⟩ := h.choose hA hB
  have low := best A B hA hB
  unfold score at low
  rw [empty, mul_zero, sub_zero] at low
  have m := mass_nonneg (V := V) h.pos.le
  obtain ⟨sparse, gap⟩ := score_bounds (t := mass r A + mass r B)
    (z := links r G C D) h.large (m C) (m D) (h.max C) (h.max D) (add_nonneg (m A) (m B))
    (links_nonneg h.pos.le _ _ _) (by linarith only [low, sq_nonneg (mass r A), sq_nonneg (mass r B)])
  have bd := upper_of_sparse h.pos.le h.degree hc sparse
  refine ⟨C, D, best, le, ?_, ?_, sparse⟩
  · linarith only [bd, big, gap, h.total, h.large]
  · linarith only [gap, big]


private theorem square_loss {a b q : ℚ} (hq : 0 ≤ q) (ha : a ≤ q) (hb : b ≤ a)
    (loss : a ≤ b + e) : a^2 ≤ b^2 + 2*q*e := by
  have h := mul_le_mul_of_nonneg_right (show a+b ≤ 2*q by linarith) (sub_nonneg.mpr hb)
  linarith only [h, mul_le_mul_of_nonneg_left (show a-b ≤ e by linarith) hq]

theorem Bounds.score_image (h : Bounds G r k d e) (nf : Nearly G r e f)
    (A B : Finset V) :
    score G r k A B ≤ score G r k (A.image f) (B.image f) + 1/16 := by
  have hk : 0 < k := by linarith [h.large]
  have hl := mul_le_mul_of_nonneg_left
    (show mass r A + mass r B ≤ mass r (A.image f) + mass r (B.image f) + 2*e by
      linarith only [nf.loss A, nf.loss B]) (show 0 ≤ k^3 by positivity)
  have hu (S : Finset V) :=
    square_loss (sq_nonneg k) (h.max S) (mass_image h.pos.le f S) (nf.loss S)
  have hp := links_image h.pos.le f A B (fun x => nf.row x B)
  have he : links r G (A.image f) (B.image f) ≤ links r G A B + k^2 * e :=
    hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.max A) h.error))
  unfold score
  linarith only [h.cost, hu A, hu B, hl, mul_le_mul_of_nonneg_left he (show 0 ≤ k^6 by positivity)]

theorem Bounds.image_sparse (h : Bounds G r k d e) (P : Pair G r k d A B)
    (nf : Nearly G r e f) : links r G (A.image f) (B.image f) ≤ 2 := by
  have hk : 0 < k := by linarith [h.large]
  have hp := links_image h.pos.le f A B (fun x => nf.row x B)
  have hc : 4*k^2 ≤ 2*k^3 + 4*k^2 + k^8 := by
    linarith only [show 0 ≤ k^3 by positivity, show 0 ≤ k^8 by positivity]
  linarith only [P.sparse, hp, h.cost, mul_le_mul_of_nonneg_right hc h.error,
    mul_le_mul_of_nonneg_right (h.max A) h.error]

theorem Bounds.both_large (h : Bounds G r k d e) (P : Pair G r k d A B)
    (nf : Nearly G r e f) : 5*k ≤ mass r (A.image f) ∧ 5*k ≤ mass r (B.image f) := by
  constructor
  · linarith only [nf.loss A, P.size, h.small, h.large]
  · linarith only [nf.loss B, P.size, P.orient, h.small, h.large]

variable {g : V → V}

theorem Bounds.other_inter (h : Bounds G r k d e) (P : Pair G r k d A B)
    (nf : Nearly G r e f) (ng : Nearly G r e g)
    (ha : 1 ≤ mass r (A.image f ∩ A.image g)) : 1 ≤ mass r (B.image f ∩ B.image g) := by
  have low := uncross h.pos.le G (A.image f) (B.image f) (A.image g) (B.image g)
  have l : links r G (A.image f ∩ A.image g) (B.image f ∪ B.image g) ≤ 4 := by
    linarith only [low, h.image_sparse P nf, h.image_sparse P ng,
      links_nonneg h.pos.le G (A.image f ∪ A.image g) (B.image f ∩ B.image g)]
  have bound := upper_of_sparse h.pos.le h.degree ha l
  linarith only [bound, P.orient, P.excess, h.total, nf.loss B, ng.loss B,
    h.small, h.large, mass_union r (B.image f) (B.image g)]


omit [Fintype V] in
private theorem gain (A C : Finset V) :
    (k^3 * mass r (A ∪ C) + mass r (A ∪ C)^2) +
      (k^3 * mass r (A ∩ C) + mass r (A ∩ C)^2) =
      (k^3 * mass r A + mass r A^2) + (k^3 * mass r C + mass r C^2) +
        2 * mass r (A \ C) * mass r (C \ A) := by
  have diff := mass_diff r C A
  rw [inter_comm C A] at diff
  rw [eq_sub_of_add_eq (mass_union r A C), eq_sub_of_add_eq (mass_diff r A C),
    eq_sub_of_add_eq diff]
  ring

omit [Fintype V] in
theorem score_uncross (hr : 0 ≤ r) {k : ℚ}
    (A B C D : Finset V) :
    score G r k A B + score G r k C D +
        2 * (mass r (A \ C) * mass r (C \ A) + mass r (B \ D) * mass r (D \ B)) ≤
      score G r k (A ∩ C) (B ∪ D) + score G r k (A ∪ C) (B ∩ D) := by
  have cost := mul_le_mul_of_nonneg_left (uncross hr G A B C D)
    (show 0 ≤ k^6 by positivity)
  unfold score
  linarith only [cost, gain (r := r) (k := k) A C, gain (r := r) (k := k) B D]

theorem Bounds.close_pair (h : Bounds G r k d e) (P : Pair G r k d A B)
    (nf : Nearly G r e f) (ng : Nearly G r e g)
    (ha : 1 ≤ mass r (A.image f ∩ A.image g)) :
    mass r (A.image f \ A.image g) ≤ 1 ∧ mass r (B.image f \ B.image g) ≤ 1 := by
  have hb := h.other_inter P nf ng ha
  have xa := h.both_large P nf
  have ua : 1 ≤ mass r (A.image f ∪ A.image g) :=
    le_trans (by linarith only [xa, h.large]) (mass_mono h.pos.le subset_union_left)
  have ub : 1 ≤ mass r (B.image f ∪ B.image g) :=
    le_trans (by linarith only [xa, h.large]) (mass_mono h.pos.le subset_union_left)
  let product (S : Finset V) := mass r (S.image f \ S.image g) * mass r (S.image g \ S.image f)
  have low : 2 * (product A + product B) ≤ 1/8 := by
    unfold product
    have hp := score_uncross (G := G) (k := k) h.pos.le (A.image f) (B.image f) (A.image g) (B.image g)
    linarith only [hp, h.score_image nf A B, h.score_image ng A B,
      P.best _ _ ha ub, P.best _ _ ua hb]
  have bound (S : Finset V) (small : 2 * product S ≤ 1/8) :
      mass r (S.image f \ S.image g) ≤ 1 := by
    by_contra! huge
    have rev := mass_diff r (S.image g) (S.image f)
    rw [inter_comm] at rev
    have large : 3/4 ≤ mass r (S.image g \ S.image f) := by
      linarith only [rev, h.small, huge, ng.loss S, mass_image h.pos.le f S,
        mass_diff r (S.image f) (S.image g)]
    unfold product at small
    linarith only [small, mul_le_mul huge.le large (by norm_num) (by linarith)]
  have pos (S : Finset V) : 0 ≤ product S :=
    mul_nonneg (mass_nonneg h.pos.le _) (mass_nonneg h.pos.le _)
  exact ⟨bound A (by linarith only [low, pos B]), bound B (by linarith only [low, pos A])⟩

end CernyExpansion
