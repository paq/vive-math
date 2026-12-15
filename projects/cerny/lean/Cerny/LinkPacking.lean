module

public import Cerny.Edges
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole

/-!
# Size Bounds for Set Families Separated by Edge Counts

Assume the total vertex mass is at most 1. Whenever two sets are distinguished by edge-count
differences, subtracting a scaled difference of rectangle indicators from the adjacency matrix
strictly decreases its sum of squares. Partitioning the remaining sets by the difference of their
intersection masses with these two sets approximately preserves edge-count separation within each
interval, allowing the step to be iterated.
-/

@[expose] public section

namespace CernyLinkPacking

open CernyExpansion Finset

variable {V I : Type*} [DecidableEq V] [Fintype V]
variable {r ε δ : ℚ} {G : V → Finset V} {A B C D : Finset V}
variable {m t : ℕ}

private def query (r : ℚ) (H : V → V → ℚ) (D B : Finset V) :=
  r^2 * ∑ x ∈ D, ∑ y ∈ B, H x y

private def energy (r : ℚ) (H : V → V → ℚ) :=
  r^2 * ∑ x, ∑ y, H x y ^ 2

private def adj (G : V → Finset V) (x y : V) : ℚ := if y ∈ G x then 1 else 0

omit [Fintype V] in
private theorem query_adj (r : ℚ) (G : V → Finset V) (D B : Finset V) :
    query r (adj G) D B = links r G D B := by
  simp only [query,adj,links,mass,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
    inter_comm B]
  ring

variable (hr : 0 ≤ r) (total : mass r (univ : Finset V) ≤ 1)

include hr total in
omit [DecidableEq V] in
private theorem full (a : ℚ) (ha : 0 ≤ a) :
    r^2 * (∑ _ : V, ∑ _ : V, a) ≤ a := by
  have h := pow_le_pow_left₀ (mass_nonneg hr _) total 2
  simp only [sum_const, nsmul_eq_mul]
  unfold mass at h
  nlinarith only [mul_le_mul_of_nonneg_right h ha]

include hr total in
private theorem energy_adj (G : V → Finset V) : energy r (adj G) ≤ 1 := by
  refine le_trans ?_ (full hr total 1 zero_le_one)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by unfold adj; split <;> norm_num

private def update (H : V → V → ℚ) (ε : ℚ) (A B C : Finset V) (x y : V) : ℚ :=
  H x y - if x ∈ A then (if y ∈ B then ε else 0) - (if y ∈ C then ε else 0) else 0

private def bias (r : ℚ) (B C U : Finset V) := mass r (U ∩ B) - mass r (U ∩ C)

omit [Fintype V] in
private theorem query_update (r ε : ℚ) (H : V → V → ℚ) (A B C D U : Finset V) :
    query r (update H ε A B C) D U =
      query r H D U - ε * mass r (D ∩ A) * bias r B C U := by
  have row (x : V) : (∑ y ∈ U, update H ε A B C x y) =
      (∑ y ∈ U, H x y) -
        if x ∈ A then ((U ∩ B).card : ℚ) * ε - ((U ∩ C).card : ℚ) * ε else 0 := by
    by_cases h : x ∈ A <;> simp [update,h,sum_sub_distrib,sum_ite_mem]
  simp only [query,row,sum_sub_distrib,sum_ite_mem,sum_const,nsmul_eq_mul,bias,mass]
  ring

include hr total in
/-- The matrix update contributes at least 2ε² from the cross term and at most ε² from the quadratic term. -/
private theorem drop (H : V → V → ℚ) (he : 0 ≤ ε)
    (gap : ε ≤ query r H A B - query r H A C) :
    energy r (update H ε A B C) + ε^2 ≤ energy r H := by
  have point (x y : V) : update H ε A B C x y ^ 2 ≤ H x y ^ 2 + ε^2 -
      2*ε*((if x ∈ A then if y ∈ B then H x y else 0 else 0) -
           (if x ∈ A then if y ∈ C then H x y else 0 else 0)) := by
    unfold update
    split_ifs <;> nlinarith only [sq_nonneg ε]
  have rect (U : Finset V) : (∑ x, ∑ y, if x ∈ A then if y ∈ U then H x y else 0 else 0) =
      ∑ x ∈ A, ∑ y ∈ U, H x y := by
    have row (x : V) : (∑ y, if x ∈ A then if y ∈ U then H x y else 0 else 0) =
        if x ∈ A then ∑ y ∈ U, H x y else 0 := by
      by_cases h : x ∈ A <;> simp [h,sum_ite_mem]
    simp only [row,sum_ite_mem,univ_inter]
  have up := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => point x y)
    (sq_nonneg r)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,rect] at up
  have cross := mul_le_mul_of_nonneg_left gap he
  unfold query at cross
  unfold energy
  nlinarith only [up,cross,full hr total _ (sq_nonneg ε)]

private def bin (m : ℕ) (z : ℚ) : ℕ := ⌊(m : ℚ)*(z+1)⌋₊

include hr total in
private theorem bias_bounds (B C U : Finset V) :
    -1 ≤ bias r B C U ∧ bias r B C U ≤ 1 := by
  have bound (E : Finset V) := (mass_mono hr (subset_univ E)).trans total
  unfold bias
  constructor <;> linarith only [bound (U ∩ B),bound (U ∩ C),
    mass_nonneg hr (U ∩ B),mass_nonneg hr (U ∩ C)]

private theorem bin_mem {z : ℚ} (m : ℕ) (hz : z ≤ 1) : bin m z ∈ range (2*m+1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.floor_le_of_le
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℚ) m)]

private theorem bin_close {u v : ℚ} (hu : -1 ≤ u) (hv : -1 ≤ v) (same : bin m u = bin m v) :
    (m : ℚ) * |u-v| ≤ 1 := by
  have low (x : ℚ) (h : -1 ≤ x) : (bin m x : ℚ) ≤ m*(x+1) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have high (x : ℚ) : (m : ℚ)*(x+1) < (bin m x : ℚ)+1 := Nat.lt_floor_add_one _
  have eq := congrArg (Nat.cast : ℕ → ℚ) same
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) m), ← abs_mul, abs_le]
  constructor <;> linarith only [high u,high v,low u hu,low v hv,eq]

include hr total in
private theorem keep (he : 0 ≤ ε) {H : V → V → ℚ} {U W : Finset V}
    (same : bin m (bias r B C U) = bin m (bias r B C W))
    (sep : ε*((m : ℚ)+(t+1)) ≤ m * |query r H D U - query r H D W|) :
    ε*((m : ℚ)+t) ≤ m * |query r (update H ε A B C) D U -
      query r (update H ε A B C) D W| := by
  have close := bin_close (bias_bounds hr total B C U).1 (bias_bounds hr total B C W).1 same
  have mass_le := (mass_mono hr (subset_univ (D ∩ A))).trans total
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left close (mass_nonneg hr (D ∩ A))) he
  let a := query r H D U - query r H D W
  let b := ε * mass r (D ∩ A) * (bias r B C U - bias r B C W)
  have correction : (m : ℚ)*|b| ≤ ε := by
    unfold b
    rw [abs_mul,abs_of_nonneg (mul_nonneg he (mass_nonneg hr _))]
    linarith only [bound,mul_le_mul_of_nonneg_left mass_le he]
  have tri : |a| ≤ |a-b|+|b| := by simpa using abs_sub_le a b 0
  rw [query_update,query_update]
  have eq : query r H D U - ε * mass r (D ∩ A) * bias r B C U -
      (query r H D W - ε * mass r (D ∩ A) * bias r B C W) = a-b := by
    unfold a b
    ring
  rw [eq]
  change ε*((m : ℚ)+(t+1)) ≤ m * |a| at sep
  linarith only [sep,correction,mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg (α := ℚ) m)]

include hr total in
/-- Require separation ε(1+t/m) with t steps remaining. Restricting to indices in the same
interval loses at most ε/m per step, so the induction hypothesis applies to the updated matrix. -/
private theorem energy_many (he : 0 < ε) (hm : 0 < m)
    (sets : I → Bool → Finset V) (S : Finset I) (H : Bool → V → V → ℚ)
    (large : (2*m+1)^t < S.card)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ c D, ε*((m : ℚ)+t) ≤
      m * |query r (H c) D (sets i c) - query r (H c) D (sets j c)|) :
    (t : ℚ)*ε^2 ≤ energy r (H false) + energy r (H true) := by
  induction t generalizing S H with
  | zero =>
    have nn (c) : 0 ≤ energy r (H c) :=
      mul_nonneg (sq_nonneg r) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    simpa using add_nonneg (nn false) (nn true)
  | succ t ih =>
    have size : 1 < S.card := lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) large
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
    obtain ⟨c,A,h⟩ := sep i hi j hj ne
    have big : ε ≤ |query r (H c) A (sets i c) - query r (H c) A (sets j c)| := by
      apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℚ) |>.mpr hm)).mp
      linarith only [h,mul_nonneg he.le (Nat.cast_nonneg (α := ℚ) (t+1))]
    obtain ⟨B,C,gap⟩ : ∃ B C, ε ≤ query r (H c) A B - query r (H c) A C := by
      rcases le_abs.mp big with h|h
      · exact ⟨_,_,h⟩
      · exact ⟨sets j c,sets i c,by linarith only [h]⟩
    let H' (b : Bool) := if b = c then update (H c) ε A B C else H b
    have descent : energy r (H' false) + energy r (H' true) + ε^2 ≤
        energy r (H false) + energy r (H true) := by
      have hd := drop hr total _ he.le gap
      cases c <;> simp only [H',ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false] <;>
        linarith only [hd]
    let f (p : I) := bin m (bias r B C (sets p c))
    have values (p : I) (_ : p ∈ S) : f p ∈ range (2*m+1) :=
      bin_mem m (bias_bounds hr total _ _ _).2
    obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (n := (2*m+1)^t) values (by rwa [card_range,← pow_succ'])
    have remain := ih (S.filter fun p => f p = b) H' hb
    suffices h : (t : ℚ)*ε^2 ≤ energy r (H' false) + energy r (H' true) by
      rw [Nat.cast_succ]
      linarith only [h,descent]
    apply remain
    intro p hp q hq hpq
    obtain ⟨hp,hpb⟩ := mem_filter.mp hp
    obtain ⟨hq,hqb⟩ := mem_filter.mp hq
    obtain ⟨d,D,hd⟩ := sep p hp q hq hpq
    refine ⟨d,D,?_⟩
    rw [Nat.cast_succ] at hd
    by_cases eq : d = c
    · subst d
      simp only [H',ite_true]
      exact keep hr total he.le (hpb.trans hqb.symm) hd
    · simp only [H',eq,ite_false]
      linarith only [hd,he]

/-- Each step decreases the sum of squares by at least (δ/2)², starting from at most 2. -/
def depth (δ : ℚ) : ℕ := ⌊8 / δ^2⌋₊ + 1

/-- Upper bound on the family size, independent of the number of vertices and their individual masses. -/
def bound (δ : ℚ) : ℕ := (2*depth δ+1)^(depth δ)

theorem bound_pos (δ : ℚ) : 0 < bound δ := Nat.pow_pos (Nat.succ_pos _)

private theorem depth_large (hδ : 0 < δ) : 2 < (depth δ : ℚ) * (δ/2)^2 := by
  have h : 8 / δ^2 < (depth δ : ℚ) := by
    simpa only [depth,Nat.cast_succ] using Nat.lt_floor_add_one (8 / δ^2)
  linarith only [(div_lt_iff₀ (by positivity : 0 < δ^2)).mp h]

variable [Fintype I]

include hr total in
/-- Each component may use a different graph, and the component distinguishing two pairs may
be chosen per pair of indices. No graph symmetry is assumed. -/
theorem two (hδ : 0 < δ) (G : Bool → V → Finset V) (sets : I → Bool → Finset V)
    (sep : ∀ i j, i ≠ j → ∃ c D, δ ≤
      |links r (G c) D (sets i c) - links r (G c) D (sets j c)|) :
    Fintype.card I ≤ bound δ := by
  by_contra! big
  let m := depth δ
  have hm : 0 < m := Nat.succ_pos _
  have large : (2*m+1)^m < (univ : Finset I).card := by rwa [card_univ]
  have main : (m : ℚ)*(δ/2)^2 ≤
      energy r (adj (G false)) + energy r (adj (G true)) := by
    apply energy_many hr total (by positivity) hm sets univ (fun c => adj (G c)) large
    intro i _ j _ ne
    obtain ⟨c,D,hd⟩ := sep i j ne
    refine ⟨c,D,?_⟩
    rw [query_adj,query_adj]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℚ) m)]
  exact (depth_large hδ).not_ge (main.trans (by
    linarith only [energy_adj hr total (G false),energy_adj hr total (G true)]))

include hr total in
/-- Any two distinct pairs differ by at least δ in edge count from some set in at least one component. -/
theorem pairs (hδ : 0 < δ) (B C : I → Finset V)
    (sep : ∀ i j, i ≠ j →
      (∃ D, δ ≤ |links r G D (B i) - links r G D (B j)|) ∨
      (∃ D, δ ≤ |links r G D (C i) - links r G D (C j)|)) :
    Fintype.card I ≤ bound δ := by
  apply two hr total hδ (fun _ => G) (fun i c => if c then C i else B i)
  intro i j ne
  rcases sep i j ne with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

include hr total in
/-- Upper bound for a single family of sets. -/
theorem single (hδ : 0 < δ) (B : I → Finset V)
    (sep : ∀ i j, i ≠ j → ∃ D, δ ≤ |links r G D (B i) - links r G D (B j)|) :
    Fintype.card I ≤ bound δ :=
  pairs hr total hδ B B (G := G) fun i j h => .inl (sep i j h)

end CernyLinkPacking
