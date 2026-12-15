module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Potential summing costs over rank intervals

The variable x increases as the rank decreases. Bounding the cost of each increment z
by a difference of F bounds the total by the difference between F 1 and F b regardless
of how the increments are chosen. All estimates below are carried out over the rationals.
-/

@[expose] public section

namespace CernyPotential

/-- For 1/3 ≤ c ≤ 2/5, reduce the slope over the first 1/12 of the second half. -/
def gain (c : ℚ) : ℚ := if 1/3 ≤ c ∧ c ≤ 2/5 then 3*c-1 else 0

def rebate (c y : ℚ) : ℚ := if y ≤ 1/12 then gain c else 0

theorem gain_bounds (c : ℚ) : 0 ≤ gain c ∧ gain c ≤ 1 := by
  unfold gain
  split <;> constructor <;> linarith

theorem rebate_bounds (c y : ℚ) : 0 ≤ rebate c y ∧ rebate c y ≤ 1 := by
  unfold rebate
  split
  · exact gain_bounds c
  · norm_num

def tail (c x : ℚ) : ℚ :=
  min (x - 1/2) (c^2 + (1+c - rebate c (x - (1+c)/2)) * (x - (1+c)/2))

def early (b c : ℚ) : ℚ := min (min (c^2) (c/2)) (b^2/2)

def h (c : ℚ) : ℚ := (1+c)/2

def q (c : ℚ) : ℚ := max 0 (1/2 - c)

def base (c : ℚ) : ℚ := min (c^2) (c/2)

/-- Since the slope changes only over the first 1/12, the subtracted term becomes constant beyond this point. -/
def quad (c y : ℚ) : ℚ :=
  ((1+c)*y^2 - c*(max 0 (y - q c))^2 - gain c * (min y (1/12))^2)/2

def F (b c δ x : ℚ) : ℚ :=
  early b c * x + (base c - early b c) * max 0 (x - h c + δ) +
    quad c (max 0 (x - h c))

variable {b c δ x y z : ℚ}

private theorem early_nonneg (b : ℚ) (hc : 0 ≤ c) : 0 ≤ early b c :=
  le_min (le_min (sq_nonneg _) (by positivity)) (by positivity)

private theorem gap_nonneg (b c : ℚ) : 0 ≤ base c - early b c :=
  sub_nonneg.mpr (min_le_left _ _)

private theorem base_eq (hc : 0 ≤ c) : base c = c/2 - c*q c := by
  unfold base q
  rcases le_total c (1/2) with hle|hle
  · rw [max_eq_right (by linarith), min_eq_left (by nlinarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by nlinarith)]
    ring

private def slope (c y : ℚ) : ℚ := (1+c - rebate c y)*y - c * max 0 (y - q c)

private theorem slope_nonneg (hc : 0 ≤ c) (hy : 0 ≤ y) : 0 ≤ slope c y := by
  have he : max 0 (y - q c) ≤ y := max_le hy (sub_le_self _ (le_max_left _ _))
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left he hc, mul_le_mul_of_nonneg_right (rebate_bounds c y).2 hy]

private theorem clipped (c : ℚ) (hxy : x ≤ y) :
    gain c * ((min y (1/12))^2 - (min x (1/12))^2) ≤
      (y-x)^2 + 2 * rebate c x * x * (y-x) := by
  rw [rebate]
  split
  next hx =>
    have e : (min y (1/12))^2 ≤ y^2 := by
      rcases le_total y (1/12) with hy|hy
      · rw [min_eq_left hy]
      · rw [min_eq_right hy]
        nlinarith
    rw [min_eq_left hx]
    linarith only [mul_le_mul_of_nonneg_left e (gain_bounds c).1,
      mul_le_mul_of_nonneg_right (gain_bounds c).2 (sq_nonneg (y-x))]
  next hx =>
    have low := (not_le.mp hx).le
    rw [min_eq_right low, min_eq_right (low.trans hxy)]
    linarith only [sq_nonneg (y-x)]

/-- Even when crossing a switching point, the increment is at least the tangent increment at the starting point. -/
private theorem tangent (hc : 0 ≤ c) (hxy : x ≤ y) :
    slope c x * (y-x) ≤ quad c y - quad c x := by
  let u := max 0 (x - q c)
  let v := max 0 (y - q c)
  have hu : 0 ≤ u := le_max_left _ _
  have huv : u ≤ v := max_le_max le_rfl (by linarith)
  have hdiff : v - u ≤ y - x := by
    have hx : x - q c ≤ u := le_max_right _ _
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  have hsq : (v-u)^2 ≤ (y-x)^2 := by
    nlinarith only [hdiff, huv]
  change ((1+c - rebate c x)*x - c*u) * (y-x) ≤
    ((1+c)*y^2-c*v^2 - gain c * (min y (1/12))^2)/2 -
      ((1+c)*x^2-c*u^2 - gain c * (min x (1/12))^2)/2
  linarith only [clipped c hxy, mul_le_mul_of_nonneg_left hsq hc,
    mul_le_mul_of_nonneg_left hdiff (mul_nonneg hc hu)]

private theorem quad_mono (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    quad c x ≤ quad c y :=
  sub_nonneg.mp ((mul_nonneg (slope_nonneg hc hx) (sub_nonneg.mpr hxy)).trans (tangent hc hxy))

private theorem quad_nonneg (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ quad c x := by
  have hq : 0 ≤ q c := le_max_left _ _
  have hzero : quad c 0 = 0 := by
    unfold quad
    rw [max_eq_left (by linarith : 0 - q c ≤ 0), min_eq_left (by norm_num : (0:ℚ) ≤ 1/12)]
    ring
  exact hzero.symm.le.trans (quad_mono hc le_rfl hx)

/-- The first-half cost remains a valid lower bound even past the switching point. -/
theorem early_le (hc : 0 ≤ c) (hz : 0 ≤ z) :
    z * early b c ≤ F b c δ (x+z) - F b c δ x := by
  have a : max 0 (x - h c + δ) ≤ max 0 (x + z - h c + δ) :=
    max_le_max le_rfl (by linarith)
  have e : max 0 (x - h c) ≤ max 0 (x + z - h c) :=
    max_le_max le_rfl (by linarith)
  unfold F
  linarith only [mul_le_mul_of_nonneg_left a (gap_nonneg b c),
    quad_mono hc (le_max_left _ _) e]

theorem F_mono (hc : 0 ≤ c) : Monotone (F b c δ) := by
  intro x y hxy
  have hz := sub_nonneg.mpr hxy
  have a := early_le (b := b) (δ := δ) (x := x) hc hz
  rw [add_sub_cancel] at a
  exact sub_nonneg.mp ((mul_nonneg hz (early_nonneg b hc)).trans a)

private theorem tail_bound (hc : 0 ≤ c) (x : ℚ) :
    tail c x ≤ base c + slope c (max 0 (x - h c)) := by
  let g := max 0 (x - h c)
  have hg : x - (1+c)/2 ≤ g := le_max_right _ _
  have hp : 0 ≤ g := le_max_left _ _
  have same : rebate c (x - (1+c)/2) = rebate c g := by
    unfold rebate g h
    simp only [max_le_iff, (by norm_num : (0:ℚ) ≤ 1/12), true_and]
  rw [base_eq hc]
  change tail c x ≤ c/2 - c*q c + ((1+c - rebate c g)*g - c*max 0 (g-q c))
  rcases le_total (q c) g with hq|hq
  · have zero : rebate c g = 0 := by
      rw [rebate]
      split
      · rw [gain]
        have := (le_max_right 0 (1/2 - c)).trans hq
        split <;> first | rfl | linarith
      · rfl
    apply (min_le_left _ _).trans
    rw [max_eq_right (sub_nonneg.mpr hq), zero]
    linarith only [hg]
  · rw [max_eq_left (sub_nonpos.mpr hq)]
    rcases le_total c (1/2) with hle|hle
    · apply (min_le_right _ _).trans
      rw [q, max_eq_right (by linarith : 0 ≤ 1/2 - c), same]
      have coef : 0 ≤ 1+c - rebate c g := by linarith [(rebate_bounds c g).2]
      linarith only [mul_le_mul_of_nonneg_left hg coef]
    · apply (min_le_left _ _).trans
      rw [q, max_eq_left (by linarith : 1/2 - c ≤ 0)]
      have zero : rebate c g = 0 := by
        have off : ¬ (1/3 ≤ c ∧ c ≤ 2/5) := by rintro ⟨_, hh⟩; linarith
        rw [rebate]
        split
        · exact ite_eq_right off
        · rfl
      rw [zero]
      linarith only [hg, mul_nonneg hc hp]

/-- The second-half cost may be used starting δ before the boundary. -/
theorem tail_le (hc : 0 ≤ c) (hz : 0 ≤ z) (hx : (1+c)/2 - δ ≤ x) :
    z * tail c x ≤ F b c δ (x+z) - F b c δ x := by
  have h₁ : 0 ≤ x - h c + δ := by unfold h; linarith
  have h₂ : 0 ≤ x + z - h c + δ := by linarith
  have hq : slope c (max 0 (x - h c)) * z ≤
      quad c (max 0 (x + z - h c)) - quad c (max 0 (x - h c)) := by
    rcases le_total (h c) x with hle|hle
    · rw [max_eq_right (sub_nonneg.mpr hle),
        max_eq_right (by linarith : 0 ≤ x + z - h c)]
      have e := tangent hc (show x - h c ≤ x + z - h c by linarith)
      rwa [show x + z - h c - (x - h c) = z by ring] at e
    · have hn : slope c 0 = 0 := by
        unfold slope
        rw [max_eq_left (sub_nonpos.mpr (show 0 ≤ q c from le_max_left _ _))]
        ring
      rw [max_eq_left (sub_nonpos.mpr hle), hn, zero_mul]
      exact sub_nonneg.mpr (quad_mono hc le_rfl (le_max_left _ _))
  unfold F
  rw [max_eq_right h₁, max_eq_right h₂]
  linarith only [hq, mul_le_mul_of_nonneg_left (tail_bound hc x) hz]

/-- Total contribution of the second half from h to 1. -/
private theorem end_value (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    base c * (1-h c) + quad c (1-h c) = (1-c^2)/8 - c*(q c)^2/2 - gain c/288 := by
  have hq : q c ≤ 1-h c := by
    unfold q h
    exact max_le (by linarith) (by linarith)
  rw [base_eq hc, quad, max_eq_right (sub_nonneg.mpr hq)]
  by_cases hmin : 1/12 ≤ 1-h c
  · rw [min_eq_right hmin]
    unfold h
    ring
  · have off : gain c = 0 := by
      unfold h at hmin
      rw [gain, ite_eq_right (by rintro ⟨_, hh⟩; linarith)]
    rw [off]
    unfold h
    ring

private theorem integral_bound (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hδ : 0 ≤ δ) (b : ℚ) :
    F b c δ 1 - F b c δ b ≤
      early b c * max 0 (h c - b) + ((1-c^2)/8 - c*(q c)^2/2 - gain c/288) + δ := by
  have hg : 0 ≤ 1 - h c := by unfold h; linarith
  have he := early_nonneg b hc
  have hbase : base c ≤ c/2 := min_le_right _ _
  have gap : base c - early b c ≤ 1 := by linarith
  have hu := mul_le_mul_of_nonneg_left (le_max_right 0 (h c - b)) he
  have hd := mul_le_mul_of_nonneg_right gap hδ
  have hp := mul_nonneg (gap_nonneg b c) (le_max_left 0 (b - h c + δ))
  unfold F
  rw [max_eq_right hg, max_eq_right (add_nonneg hg hδ), ← end_value hc hc₁]
  linarith only [hu, hd, hp, quad_nonneg hc (le_max_left 0 (b - h c))]

private theorem small_c (hc : 0 ≤ c) (hcb : c ≤ b) (hs : c ≤ 1/10) :
    early b c * max 0 (h c - b) + ((1-c^2)/8 - c*(q c)^2/2) ≤ 1/8 := by
  have hb : max 0 (h c - b) ≤ (1-c)/2 :=
    max_le (by linarith) (by unfold h; linarith)
  have hu : early b c ≤ c^2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ := mul_le_mul hu hb (le_max_left _ _) (sq_nonneg _)
  rw [q, max_eq_right (by linarith : 0 ≤ 1/2 - c)]
  linarith only [h₁, mul_nonneg hc (show 0 ≤ 1-7*c by linarith), pow_nonneg hc 3]

/-- For fixed c, (h-b) b²/2 is maximized at b = (1+c)/3. -/
private theorem early_cubic (hc : 0 ≤ c) (hcb : c ≤ b) :
    early b c * max 0 (h c - b) ≤ (1+c)^3/108 := by
  have hb := hc.trans hcb
  rcases le_total (h c) b with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    positivity
  rw [max_eq_right (sub_nonneg.mpr hle)]
  refine (mul_le_mul_of_nonneg_right (show early b c ≤ b^2/2 from min_le_right _ _)
    (sub_nonneg.mpr hle)).trans ?_
  unfold h
  linarith only [mul_nonneg (sq_nonneg (1+c-3*b)) (show 0 ≤ 1+c+6*b by positivity)]

/-- Without the correction, the difference between 749/5832 and the bound through the second half
is (3c−1)(954c²−465c+34)/5832; the correction takes effect in the middle interval. -/
private theorem middle_c (hl : 1/10 ≤ c) (hr : c ≤ 1/2) (hcb : c ≤ b) :
    early b c * max 0 (h c - b) + ((1-c^2)/8 - c*(q c)^2/2 - gain c/288) ≤
      749/5832 := by
  have hu := early_cubic (show 0 ≤ c by linarith) hcb
  have hg := (gain_bounds c).1
  rw [q, max_eq_right (sub_nonneg.mpr hr)]
  rcases le_total c (1/3) with small|lo
  · have neg : 954*c^2-465*c+34 ≤ 0 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr small), hl]
    have prod := mul_nonneg_of_nonpos_of_nonpos (by linarith : 3*c-1 ≤ 0) neg
    linarith only [hu, prod, hg]
  have pos : 0 ≤ 3*c-1 := by linarith
  rcases le_total c (2/5) with mid|hi
  · rw [gain, ite_eq_left ⟨lo,mid⟩]
    have adj : 0 ≤ 954*c^2-465*c+34+81/4 := by
      linarith only [sq_nonneg (c-1/3), lo]
    linarith only [hu, mul_nonneg pos adj]
  · have adj : 0 ≤ 954*c^2-465*c+34 := by
      linarith only [sq_nonneg (c-2/5), hi]
    linarith only [hu, mul_nonneg pos adj, hg]

/-- For c ≥ 1/2 we have (1+c)/3 ≤ c, so the value at b = c applies. -/
private theorem large_c (hl : 1/2 ≤ c) (hcb : c ≤ b) (hr : c ≤ 1) :
    early b c * max 0 (h c - b) + ((1-c^2)/8 - c*(q c)^2/2) ≤ 1/8 := by
  have hc : 0 ≤ c := by linarith
  have hb := hc.trans hcb
  have he : early b c * max 0 (h c - b) ≤ c^2/2 * (h c - c) := by
    rcases le_total (h c) b with hle|hle
    · rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
      exact mul_nonneg (by positivity) (by unfold h; linarith)
    rw [max_eq_right (sub_nonneg.mpr hle)]
    refine (mul_le_mul_of_nonneg_right (show early b c ≤ b^2/2 from min_le_right _ _)
      (sub_nonneg.mpr hle)).trans ?_
    have h₁ : 0 ≤ b^2 + b*c + c^2 - h c * (b+c) := by
      have h₂ : h c ≤ 3*c/2 := by unfold h; linarith
      linarith only [mul_le_mul_of_nonneg_right h₂ (add_nonneg hb hc),
        mul_nonneg (sub_nonneg.mpr hcb) (show 0 ≤ b+c/2 by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hcb) h₁]
  rw [q, max_eq_left (sub_nonpos.mpr hl)]
  unfold h at he ⊢
  linarith only [he, mul_nonneg (sq_nonneg c) (show 0 ≤ 2*c-1 by linarith)]

/-- Upper bound on the cost over the full interval. -/
theorem total_le (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    F b c δ 1 - F b c δ b ≤ 749/5832 + δ := by
  have hc₁ := hcb.trans hb
  refine (integral_bound hc hc₁ hδ b).trans (add_le_add_left ?_ _)
  rcases le_total c (1/10) with hs|hs
  · linarith only [small_c hc hcb hs, (gain_bounds c).1]
  rcases le_total c (1/2) with hm|hm
  · exact middle_c hs hm hcb
  · linarith only [large_c hm hcb hc₁, (gain_bounds c).1]

end CernyPotential
