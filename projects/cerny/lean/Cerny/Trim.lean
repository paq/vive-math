module

public import Cerny.Onset

/-!
# Image Weights of a Trimmed Independent Set

Using the same power-mean average as the sparse cover, trimming a few high-degree vertices
from an independent set S leaves T whose shifted images are genuinely independent,
while the average upper bound uses internal edges of a larger sparse set B.
-/

@[expose] public section

namespace CernyTrim

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyCoverage CernySparseCover
open CernyOnset

variable {α V I : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r e p τ κ η : ℚ} {k J K : ℕ}

theorem sparse_size (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (tiny : 1/(J:ℚ) ≤ 1/10^18) (hp : 1/1000000000 ≤ p)
    (pr : Preserves M G r e K) (hk : parts ((1/(J:ℚ))^2) ≤ K)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M)
    (B : Finset V) (sp : ∀ x ∈ B, mass r (G x ∩ B) ≤ 3*error) :
    mass r B ≤ (mass r (univ : Finset V)-p)/2+1/10^9 := by
  rcases le_total (mass r B) (1/10^9) with low|big
  · linarith only [low,h.limit]
  have data : Data G r p e ((1/(J:ℚ))^2) (1/10^9) :=
    {h with ge := by norm_num, le := by linarith}
  have b := pollard data pr hk one sync big big
  have up := links_upper h.pos.le B B sp
  unfold error at up
  linarith only [up,b,h.max B,pow_le_pow_left₀ (by positivity) tiny 2]

theorem integral (s : Scale κ error τ η k J) (d : Data G r p e ((1/(J:ℚ))^2) 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ))) (hk : 0 < κ) (hp : κ ≤ p)
    (A : Finset V) (bound : mass r (close r G τ A) ≤ (mass r (univ : Finset V)-p)/2+1/10^9) :
    r * ∑ x, test r G k A x ≤ ((mass r (univ : Finset V)-p)/2+2/10^9)*p^k := by
  have l := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => CernySparseCover.upper s d hi he hk hp A x) d.pos.le
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_add,
    ← mul_assoc,integral_incidence,← mul_assoc] at l
  change _ ≤ mass r (close r G τ A)*p^k + mass r (univ : Finset V)*(error*p^k) at l
  have pos := pow_nonneg (hk.trans_le hp).le k
  unfold error at l
  linarith only [l,mul_le_mul_of_nonneg_right bound pos,
    mul_le_mul_of_nonneg_right d.total pos,pos]

theorem upper (s : Scale κ error τ η k J) (d : Data G r p e ((1/(J:ℚ))^2) 0)
    (hk : 0 < κ) (hp : κ ≤ p) (A B : I → Finset V)
    (low : ∀ i x, incidence (A i) x * ((1-error)*p^k) ≤ test r G k (B i) x)
    (high : ∀ i, r * ∑ x, test r G k (B i) x ≤ ((mass r (univ : Finset V)-p)/2+2/10^9)*p^k)
    (osc : ∀ x y, avg (fun i => test r G k (B i) x) ≤ avg (fun i => test r G k (B i) y) + η)
    (x : V) :
    mass r (univ : Finset V)*frequency A x ≤ (mass r (univ : Finset V)-p)/2+1/10^8 := by
  have pos := pow_pos (hk.trans_le hp) k
  have row : frequency A x * ((1-error)*p^k) ≤ avg (fun i => test r G k (B i) x) := by
    rw [frequency,← avg_mul_right]
    exact avg_mono fun i => low i x
  have point (y : V) := row.trans (osc x y)
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun y _ => point y) d.pos.le
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_add,
    ← mul_assoc,← mul_assoc r,← avg_sum (fun i y => test r G k (B i) y),← avg_mul_left] at h
  have cap : frequency A x ≤ 1 :=
    avg_upper (fun i => by unfold incidence; split <;> norm_num)
  have le : mass r (univ : Finset V)*frequency A x ≤ 1 := (mul_le_mul_of_nonneg_left cap (mass_nonneg d.pos.le (univ : Finset V))).trans
    (by rw [mul_one]; exact d.total)
  have small := s.relative.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hp k) (s.pos.trans_le s.upper).le)
  have a := avg_upper high
  have u := mul_le_mul_of_nonneg_right d.total s.precision.le
  apply le_of_mul_le_mul_right _ pos
  unfold mass at le a u ⊢
  unfold error at h small
  linarith only [a,h,u,small,mul_le_mul_of_nonneg_right le pos.le,pos]

end CernyTrim
