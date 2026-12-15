module

public import Cerny.Degree
public import Cerny.BlockRefinement
public import Cerny.Potential
public import Mathlib.Tactic.FieldSimp

/-!
# Cost of compressing a set of fixed size

Divide degrees and set sizes by the number of states n, and divide step counts by n².
Let m be the image size and a the set size. Using c = 1 − m/n and x = 1 − a/n,
we rewrite the three upper bounds obtained by counting in the merge graph.
-/

@[expose] public section

namespace CernyRates

open CernyDegree CernyBlockTransport CernyPotential

variable {n m a d t K J D : ℕ}

theorem fraction_le {a b : ℕ} (hn : 0 < n) (hb : 0 < b) (h : a * b ≤ n) :
    (a : ℚ) / n ≤ 1 / (b : ℚ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem small_fraction (hn : 0 < n) (hj : 0 < J) (hkj : 20 * J ≤ K)
    (h : d * K ≤ 20 * n) : (d : ℚ) / n ≤ 1 / (J : ℚ) := by
  apply fraction_le hn hj
  have bound := (Nat.mul_le_mul_left d hkj).trans h
  nlinarith only [bound]

theorem fraction_mono (hn : 0 < n) (ha : a ≤ m) :
    (↑(n-m) : ℚ) / n ≤ (↑(n-a) : ℚ) / n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left ha _)) (by positivity)

theorem norm_gap (hn : 0 < n) (hm : m ≤ n) (ha : a ≤ n)
    (hk : 0 < K) (high : (2*a+d)*K ≤ m*K + 20*m) :
    (d : ℚ) / n ≤ 2*((↑(n-a) : ℚ) / n) - 1 - (↑(n-m) : ℚ) / n + 20/(K : ℚ) := by
  have h : (2*(a : ℚ)+d)*K ≤ (m : ℚ)*K + 20*m := by exact_mod_cast high
  have hmn : (m : ℚ) ≤ n := by exact_mod_cast hm
  rw [Nat.cast_sub ha, Nat.cast_sub hm]
  field_simp
  linarith only [h, hmn]

theorem norm_count (hn : 0 < n) (hm : m ≤ n)
    (ht : 2*t ≤ edgeBound n m d (2*D) D) :
    let c := (↑(n-m) : ℚ)/n
    let p := (d : ℚ)/n
    let z := (D : ℚ)/n
    (t : ℚ)/(n : ℚ)^2 ≤ c^2 + (1+c)*p/2 + 3*z ∧
    (t : ℚ)/(n : ℚ)^2 ≤ (c+p)/2 + 3*z/2 := by
  obtain ⟨left,right⟩ := le_min_iff.mp ht
  have h := Nat.cast_le (α := ℚ) |>.mpr left
  have g := Nat.cast_le (α := ℚ) |>.mpr right
  push_cast at h g
  rw [Nat.cast_sub hm] at h g ⊢
  dsimp only
  constructor
  · field_simp
    linarith only [h]
  · field_simp
    linarith only [g]

theorem switching (hj : 100 ≤ J) : 20*J ≤ J^8 := by
  have h : J^2 ≤ J^8 := Nat.pow_le_pow_right (by omega) (by decide)
  exact (show 20*J ≤ J^2 by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans h

/-- For large sets, the higher-degree branch drops out. -/
theorem small_degree (hn : 0 < n) (hm : m ≤ n) (ha : a ≤ n)
    (hj : 0 < J) (hk : 20 * J ≤ K)
    (either : d * K < 10 * m ∨ (2*a+d)*K ≤ m*K + 20*m)
    (hx : (↑(n-a) : ℚ) / n < (1+(↑(n-m) : ℚ) / n)/2 - 1/(J : ℚ)) :
    d * K ≤ 10*n := by
  rcases either with h|h
  · omega
  have kp : 0 < K := by omega
  have limit : 20 / (K : ℚ) ≤ 1 / (J : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hk
  have hd : 0 ≤ (d : ℚ)/n := by positivity
  exfalso
  linarith only [limit, hd, hx, norm_gap hn hm ha kp h, show 0 < 1/(J : ℚ) by positivity]

theorem large_degree (hn : 0 < n) (hm : m ≤ n) (ha : a ≤ n)
    (hj : 0 < J) (hk : 20 * J ≤ K)
    (either : d * K < 10 * m ∨ (2*a+d)*K ≤ m*K + 20*m)
    (hx : (1+(↑(n-m) : ℚ) / n)/2 - 1/(J : ℚ) ≤ (↑(n-a) : ℚ) / n) :
    (d : ℚ)/n ≤ 2*((↑(n-a) : ℚ) / n) - 1 - (↑(n-m) : ℚ) / n + 3 * (1/(J : ℚ)) := by
  rcases either with h|h
  · linarith only [hx, small_fraction hn hj hk (d := d) (by omega)]
  have kp : 0 < K := by omega
  have limit : 20 / (K : ℚ) ≤ 1 / (J : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hk
  linarith only [limit, norm_gap hn hm ha kp h, show 0 < 1/(J : ℚ) by positivity]

/-- Normalize the upper bound obtained by counting blocks of size at least 2. -/
theorem norm_refined (hn : 0 < n) (hm : m ≤ n)
    (ht : 2*t ≤ CernyBlockRefinement.refined n m d (2*D) D) :
    let c := (↑(n-m) : ℚ)/n
    let p := (d : ℚ)/n
    let z := (D : ℚ)/n
    (t : ℚ)/(n : ℚ)^2 ≤ max (c^2 + (1-c)*p) (c^2/2+p) + 3*z := by
  rw [CernyBlockRefinement.refined, ← max_add_add_right] at ht
  dsimp only
  rw [← max_add_add_right]
  rcases le_max_iff.mp ht with a|a
  · apply le_max_of_le_left
    have h := Nat.cast_le (α := ℚ) |>.mpr a
    push_cast at h
    rw [Nat.cast_sub hm] at h ⊢
    field_simp
    linarith only [h]
  · apply le_max_of_le_right
    have h := Nat.cast_le (α := ℚ) |>.mpr a
    push_cast at h
    rw [Nat.cast_sub hm] at h ⊢
    field_simp
    linarith only [h]

private theorem after {c x y p z δ : ℚ} (hc : 0 ≤ c) (hu : c ≤ 1) (hz : z ≤ δ)
    (hδ : 0 < δ) (hp : p ≤ 2*x - 1 - c + 3*δ)
    (h : y ≤ c^2 + (1+c)*p/2 + 3*z ∧ y ≤ (c+p)/2 + 3*z/2)
    (extra : y ≤ max (c^2 + (1-c)*p) (c^2/2+p) + 3*z) :
    y ≤ tail c x + 6*δ := by
  have le := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+c by linarith)
  rw [tail, ← min_add_add_right, le_min_iff]
  constructor
  · linarith only [h.2, hp, hz, hδ]
  by_cases mid : 1/3 ≤ c ∧ c ≤ 2/5 ∧ x - (1+c)/2 ≤ 1/12
  · rw [rebate, ite_eq_left mid.2.2, gain, ite_eq_left ⟨mid.1,mid.2.1⟩]
    rw [← max_add_add_right] at extra
    rcases le_max_iff.mp extra with a|a
    · linarith only [a, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu), hz,
        mul_nonneg hc hδ.le]
    · have bound : 2*(x-(1+c)/2) ≤ c/2 := by linarith only [mid.1, mid.2.2]
      linarith only [a, hp, hz, mul_le_mul_of_nonneg_left bound hc]
  · have off : rebate c (x - (1+c)/2) = 0 := by
      rw [rebate]
      split
      next he =>
        have none : ¬ (1/3 ≤ c ∧ c ≤ 2/5) := fun h => mid ⟨h.1,h.2,he⟩
        exact ite_eq_right none
      · rfl
    rw [off]
    linarith only [h.1, le, hz, mul_le_mul_of_nonneg_right hu hδ.le]

theorem tail_count (hn : 0 < n) (hm : m ≤ n) (hj : 0 < J) (hk : 20 * J ≤ K)
    (ht : 2*t ≤ edgeBound n m d (2*(n/divisions K)) (n/divisions K))
    (extra : 2*t ≤ CernyBlockRefinement.refined n m d (2*(n/divisions K)) (n/divisions K))
    (hp : (d : ℚ)/n ≤ 2*((↑(n-a) : ℚ) / n) - 1 - (↑(n-m) : ℚ) / n + 3 * (1/(J : ℚ))) :
    (t : ℚ)/(n : ℚ)^2 ≤ tail ((↑(n-m) : ℚ) / n) ((↑(n-a) : ℚ) / n) + 6/(J : ℚ) := by
  have hc : (↑(n-m) : ℚ) / n ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
  have step : (n/divisions K)*J ≤ n :=
    (Nat.mul_le_mul_left _ (show J ≤ K by omega)).trans (error_le K n)
  have hz := fraction_le hn hj step
  rw [show (6:ℚ)/J = 6*(1/(J:ℚ)) by ring]
  apply after (by positivity) hc hz (by positivity) _ (norm_count hn hm ht) (norm_refined hn hm extra)
  exact hp

theorem head_count (hn : 0 < n) (hm : m ≤ n) (hj : 0 < J) (hk : 20 * J ≤ K)
    (ht : 2*t ≤ edgeBound n m d (2*(n/divisions K)) (n/divisions K))
    (hd : d*K ≤ 10*n) :
    (t : ℚ)/(n : ℚ)^2 ≤ base ((↑(n-m) : ℚ) / n) + 4/(J : ℚ) := by
  have hc : (↑(n-m) : ℚ) / n ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
  have step : (n/divisions K)*J ≤ n :=
    (Nat.mul_le_mul_left _ (show J ≤ K by omega)).trans (error_le K n)
  have hz := fraction_le hn hj step
  have hp := small_fraction hn hj hk (d := d) (by omega)
  have hl := norm_count hn hm ht
  rw [show (4:ℚ)/J = 4*(1/(J:ℚ)) by ring, base, ← min_add_add_right, le_min_iff]
  constructor
  · linarith only [hl.1, hp, hz, mul_le_mul_of_nonneg_right hc (show 0 ≤ (d : ℚ)/n by positivity)]
  · linarith only [hl.2, hp, hz, show 0 < 1/(J : ℚ) by positivity]

end CernyRates
