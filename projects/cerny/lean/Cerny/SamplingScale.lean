module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bounding the sampling inequality error in terms of J

Set the number of colors m = ⌊n/J³⌋ + 1 and the complement-size slack t = ⌊n/J⌋ + 1.
Estimate the errors with integer inequalities, then divide by n² at the end to obtain a rational upper bound.
-/

@[expose] public section

namespace CernySamplingScale

variable {n J l B k m t : ℕ}

/-- Taking ⌊n / a⌋ + 1 for a positive integer a, its a-fold multiple lies between n and 2n. -/
theorem rounded {a : ℕ} (ha : 0 < a) (h : a ≤ n) :
    n ≤ (n / a + 1)*a ∧ (n / a + 1)*a ≤ 2*n := by
  rw [add_mul, one_mul]
  exact ⟨(Nat.lt_div_mul_add ha).le, by have := Nat.div_mul_le_self n a; omega⟩

/-- Error term from the variance of sampled points in the complement. -/
theorem variance (hJ : 0 < J) (hm : m * J^3 ≤ 2*n) (ht : n ≤ t*J) (hb : B ≤ n) :
    J*m*B ≤ 2*t^2 := by
  refine Nat.le_of_mul_le_mul_right (c := J^2) ?_ (by positivity)
  nlinarith only [Nat.mul_le_mul hm hb, Nat.pow_le_pow_left ht 2]

/-- Error term from collisions between selected edge endpoints and subsequent edges. -/
theorem collision (hJ : 0 < J) (hm : n ≤ m * J^3) (hmn : m ≤ n)
    (hk : k * J^8 ≤ 12*n) :
    J^2 * ((n+2*m)*k) ≤ 36*m^2 := by
  have hn : n+2*m ≤ 3*n := by omega
  refine Nat.le_of_mul_le_mul_right (c := J^6) ?_ (by positivity)
  nlinarith only [Nat.mul_le_mul hn hk, Nat.pow_le_pow_left hm 2]

/-- Bound the increase in the leading quadratic term due to rounding up and the slack t. -/
theorem main_term (hJ : 100 ≤ J) (hm : m * J^3 ≤ 2*n) (ht : t*J ≤ 2*n) (hb : B ≤ n) :
    J*(B+t+3*m)*(B+t+2*m) ≤ J*B^2 + 9*n^2 := by
  have hj : 6 ≤ J^2 := (show 6 ≤ J by omega).trans (Nat.le_pow (by decide))
  have hm' : 3*m*J ≤ n := by nlinarith only [Nat.mul_le_mul_left (m*J) hj, hm]
  have ha : J*(t+3*m) ≤ 3*n := by nlinarith only [hm', ht]
  have ha' : t+3*m ≤ n := by
    nlinarith only [ha, Nat.mul_le_mul_right (t+3*m) (show 3 ≤ J by omega)]
  have hb' : 2*B+(t+3*m) ≤ 3*n := by omega
  calc
    _ ≤ J*(B+t+3*m)*(B+t+3*m) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul ha hb']

/-- Cleared-denominator form, allocating 9n² to the main term and 6n² combined to variance and collisions. -/
theorem sample_integer (hJ : 100 ≤ J) (hn : J^3 ≤ n) (hl : l ≤ n^2) (hb : B ≤ n)
    (hk : k * J^8 ≤ 12*n)
    (sample : ∀ (m t : ℕ) [NeZero m],
      2*l*m^2*t^2 ≤ m^2*t^2*(B+t+3*m)*(B+t+2*m) + 2*l*(m^3*B + t^2*((n+2*m)*k))) :
    2*l*J ≤ J*B^2 + 15*n^2 := by
  let m := n / J^3 + 1
  let t := n / J + 1
  have hj : 0 < J := by omega
  have hp : 0 < m := Nat.succ_pos _
  have hq : 0 < t := Nat.succ_pos _
  let _ : NeZero m := ⟨hp.ne'⟩
  have hm : n ≤ m*J^3 ∧ m*J^3 ≤ 2*n := rounded (by positivity) hn
  have ht : n ≤ t*J ∧ t*J ≤ 2*n := rounded hj ((Nat.le_pow (by decide)).trans hn)
  have hmn : m ≤ n := by
    have h₂ : 2 ≤ J^3 := (show 2 ≤ J by omega).trans (Nat.le_pow (by decide))
    have h := Nat.mul_le_mul_left m h₂
    omega
  have hv := variance hj hm.2 ht.1 hb
  have hc : J*((n+2*m)*k) ≤ m^2 := by
    refine Nat.le_of_mul_le_mul_left (c := 36) ?_ (by decide)
    nlinarith only [collision hj hm.1 hmn hk,
      Nat.mul_le_mul_left (J*((n+2*m)*k)) (show 36 ≤ J by omega)]
  have ha := main_term hJ hm.2 ht.2 hb
  refine Nat.le_of_mul_le_mul_right (c := m^2*t^2) ?_ (by positivity)
  nlinarith only [Nat.mul_le_mul_left J (sample m t), Nat.mul_le_mul_left (m^2*t^2) ha,
    Nat.mul_le_mul_left (2*l*m^2) hv, Nat.mul_le_mul_left (2*l*t^2) hc,
    Nat.mul_le_mul_left (m^2*t^2) hl]

/-- Normalized sampling inequality: the error becomes uniformly small as J grows. -/
theorem sample_bound {n J l B k : ℕ} (hJ : 100 ≤ J) (hn : J^3 ≤ n) (hl : l ≤ n^2)
    (hb : B ≤ n) (hk : k * J^8 ≤ 12*n)
    (sample : ∀ (m t : ℕ) [NeZero m],
      2*l*m^2*t^2 ≤ m^2*t^2*(B+t+3*m)*(B+t+2*m) + 2*l*(m^3*B + t^2*((n+2*m)*k))) :
    (l : ℚ)/(n : ℚ)^2 ≤ ((B : ℚ)/n)^2/2 + 8/(J : ℚ) := by
  have hj : 0 < J := by omega
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h : 2*(l : ℚ)*J ≤ (J : ℚ)*B^2 + 15*(n : ℚ)^2 := by
    exact_mod_cast sample_integer hJ hn hl hb hk sample
  field_simp
  nlinarith only [h, sq_nonneg (n : ℚ)]

end CernySamplingScale
