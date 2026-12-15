module

public import Cerny.FixedDepth
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exponentially growing cost and applicability threshold with depth

At stage i, bound the remaining size by n / r^i, the cost by A b^i n², and the
applicability threshold by N d^i states. Choose s ≥ max(r, br, d) and the
largest i with s^i ≤ n/N. This yields a reset word length exponent of 3 − log_s r.
-/

@[expose] public section

namespace CernyDepthRate

open CernyFixedDepth CernyReturn

variable {A b r d s N n : ℝ}

theorem exponent (hr : 1 < r) (rs : r ≤ s) :
    0 < Real.logb s r ∧ Real.logb s r ≤ 1 := by
  have hs := hr.trans_le rs
  exact ⟨Real.logb_pos hs hr, (Real.logb_le_iff_le_rpow hs (by linarith)).mpr
    (by simpa using rs)⟩

/-- A single stage index simultaneously satisfies the threshold and cost bounds while ensuring the size-reduction rate. -/
theorem stage (hr : 1 < r) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (rs : r ≤ s) (bs : b*r ≤ s) (ds : d ≤ s) (hp : 0 < N) (large : N ≤ n) :
    ∃ i : ℕ, N*d^i ≤ n ∧ (b*r)^i ≤ n/N ∧
      n ^ Real.logb s r ≤ r^i * (r * N ^ Real.logb s r) := by
  have hs := hr.trans_le rs
  have rp : 0 < r := zero_lt_one.trans hr
  have sp := rp.trans_le rs
  have np := hp.trans_le large
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near ((one_le_div hp).mpr large) hs
  refine ⟨i,?_,(pow_le_pow_left₀ (by positivity) bs i).trans lo,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((pow_le_pow_left₀ hd ds i).trans lo)
  · have a := Real.rpow_le_rpow (by positivity : 0 ≤ n / N) hi.le
      (Real.logb_pos hs hr).le
    rw [Real.div_rpow np.le hp.le, ← Real.rpow_natCast_mul sp.le, mul_comm,
      Real.rpow_mul_natCast sp.le, Real.rpow_logb sp hs.ne' rp, pow_succ] at a
    rw [← mul_assoc]
    exact (div_le_iff₀ (by positivity : 0 < N ^ Real.logb s r)).mp a

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

/-- For a fixed automaton, assume candidates only for stages meeting the threshold. -/
theorem reset (hs : Sync M) (ha : 0 ≤ A) (hr : 1 < r) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (rs : r ≤ s) (bs : b*r ≤ s) (ds : d ≤ s) (hp : 0 < N)
    (large : N ≤ (Fintype.card Q : ℝ))
    (compress : ∀ i : ℕ, N*d^i ≤ (Fintype.card Q : ℝ) →
      ∃ w : List α, (w.length : ℝ) ≤ A*b^i * (Fintype.card Q : ℝ)^2 ∧
        (rest M w : ℝ) ≤ (r^i)⁻¹ * (Fintype.card Q : ℝ)) :
    ∃ z : List α, (z.length : ℝ) ≤
      (A/N + 1/2) * (r * N ^ Real.logb s r) *
        (Fintype.card Q : ℝ) ^ ((3 : ℝ) - Real.logb s r) ∧
      ∃ q, ∀ x, M.evalFrom x z = q := by
  let n : ℝ := Fintype.card Q
  let θ := Real.logb s r
  have np : 0 < n := hp.trans_le large
  have rp : 0 < r := zero_lt_one.trans hr
  obtain ⟨i,eligible,pay,good⟩ := stage hr hb hd rs bs ds hp large
  obtain ⟨w,cost,size⟩ := compress i eligible
  obtain ⟨z,len,done⟩ := fraction M hs w size
  have bound : r^i * (z.length : ℝ) ≤ (A/N+1/2) * n^3 := by
    calc
      _ ≤ r^i * (A*b^i * n^2 + (r^i)⁻¹ / 2 * n^3) :=
        mul_le_mul_of_nonneg_left (len.trans (add_le_add cost le_rfl)) (by positivity)
      _ = A*(b*r)^i * n^2 + n^3/2 := by rw [mul_pow]; field_simp
      _ ≤ A*(n/N) * n^2 + n^3/2 := by gcongr
      _ = _ := by ring
  refine ⟨z,?_,done⟩
  change _ ≤ (A/N+1/2) * (r * N ^ θ) * n ^ ((3:ℝ)-θ)
  rw [Real.rpow_sub np, ← mul_div_assoc, show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z.length : ℝ) * (r^i * (r * N ^ θ)) :=
      mul_le_mul_of_nonneg_left good (by positivity)
    _ = r^i * (z.length : ℝ) * (r * N ^ θ) := by ring
    _ ≤ (A/N+1/2) * n^3 * (r * N ^ θ) := by gcongr
    _ = _ := by ring

end CernyDepthRate
