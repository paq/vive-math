module

public import Cerny.Padding

/-!
# Decay Rate from Fibers of Size at Most Two

With suffix rank g, when the fraction of Y is at least g one only needs to add up to the
positive part of (1/2−g). For g ≤ 1/2 the factor 4 can be replaced by 2/(2g−1/2)
to avoid double-counting edges in the equality case.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H : ℚ} {J K : ℕ}
variable {A P Y : Finset V}
local notation "μ" => mass r (univ : Finset V)



variable {m g q β : ℚ}

theorem efficient_bound
    (lo : 1/2 ≤ m) (hi : m ≤ 1)
    (p₀ : 1/10000 ≤ p) (half : p/2 ≤ H)
    (high : m*(3*g-1)+p ≤ 3*H+3/10^18)
    (_small : 0 ≤ D) (up : D ≤ 1/2)
    (pos : 0 ≤ q) (cap : q ≤ 1/6)
    (start : 1/3 ≤ g) (stop : g ≤ 1/2)
    (wp : 0 ≤ β) (budget : β*(2*g-1/2) ≤ 2)
    (charge : p*(m*q)^2 + m*(m*q)*(H-p/2) ≤
      m*(H+(m*(1/2-g)+1/10^15))*D + 3/10^12) :
    m*(β*(3*g-1)*q^2) ≤ D+1/10^9 := by
  let B := p*q^2+q*(H-p/2)
  let U := 1/2-g
  let K := 3*g-1
  have un : 0 ≤ U := by unfold U; linarith only [stop]
  have kn : 0 ≤ K := by unfold K; linarith only [start]
  have mp : 0 < m := by linarith only [lo]
  have main : m*B ≤ (H+m*U)*D+1/10^11 := by
    apply le_of_mul_le_mul_left _ mp
    unfold B U
    linarith only [charge,lo,hi,mul_le_mul_of_nonneg_left up mp.le]
  have big : 1/13 ≤ H+m*U := by
    unfold U
    linarith only [high,p₀,lo]
  have one : 2*H*q^2 ≤ B := by
    unfold B
    linarith only [mul_nonneg (mul_nonneg pos (sub_nonneg.mpr half))
      (show 0 ≤ 1-2*q by linarith only [cap])]
  have two : 2*m*K*q^2 ≤ B+1/10^16 := by
    unfold B K
    linarith only [mul_nonneg (mul_nonneg pos (sub_nonneg.mpr half))
      (show 0 ≤ 1-6*q by linarith only [cap]),
      mul_le_mul_of_nonneg_right high (sq_nonneg q),pow_le_pow_left₀ pos cap 2]
  have ben : 0 ≤ B := by
    exact le_trans (mul_nonneg (by linarith only [p₀,half]) (sq_nonneg q)) one
  have cost : β*(K+U) ≤ 2 := by unfold K U; linarith only [budget]
  have top : β*U ≤ 2 := by linarith only [cost,mul_nonneg wp kn]
  have combined : β*K*q^2*(H+m*U) ≤ B+1/10^16 := by
    linarith only [mul_le_mul_of_nonneg_left one (mul_nonneg wp kn),
      mul_le_mul_of_nonneg_left two (mul_nonneg wp un),
      mul_le_mul_of_nonneg_right cost ben,top]
  apply le_of_mul_le_mul_left _ (show 0 < H+m*U by linarith only [big])
  unfold K at combined
  linarith only [mul_le_mul_of_nonneg_left combined mp.le,main,hi,big]

theorem Tests.efficient (h : Tests M G r p e J K)
    (hm : μ = m) (lo : 1/2 ≤ m)
    (live : Protect M r J P Y H) (avail : 1/10000 ≤ mass r P)
    (high : m*(3*g-1)+mass r P ≤ 3*H+3/10^18)
    (hd : 0 ≤ D) (sy : m*g ≤ mass r Y+1/10^15)
    (cap : ∀ v ∈ Y, mass r (G v ∩ Y) ≤ D)
    (pos : 0 ≤ q) (small : q ≤ 1/6) (deg : 2*m*q ≤ p)
    (start : 1/3 ≤ g) (wp : 4 ≤ β) (budget : β*(2*g-1/2) ≤ 2) :
    m*(β*(3*g-1)*q^2) ≤ D+1/10^9 := by
  have stop : g ≤ 1/2 := by
    linarith only [budget,mul_le_mul_of_nonneg_right wp
      (show 0 ≤ 2*g-1/2 by linarith only [start])]
  have hi := hm.symm.le.trans h.data.total
  have mp : 0 ≤ m := by linarith only [lo]
  have lp : 0 ≤ β := by linarith only [wp]
  rcases le_total D (1/2:ℚ) with up|large
  · have ch := h.refined live hd up cap avail (lo.trans hm.ge)
      (show 0 ≤ m*(1/2-g)+1/10^15 by
        linarith only [mul_nonneg mp (sub_nonneg.mpr stop)])
      (by linarith only [hm,sy]) (mul_nonneg mp pos) (by linarith only [deg])
      (by linarith only [hm,mul_le_mul_of_nonneg_left small mp])
    rw [hm] at ch
    exact efficient_bound lo hi avail live.1 high hd up pos small start stop lp budget ch
  have w : β*(3*g-1) ≤ 2 := by
    linarith only [budget,mul_nonneg lp (sub_nonneg.mpr stop)]
  have z : β*(3*g-1)*q^2 ≤ 1/18 := by
    linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg q),pow_le_pow_left₀ pos small 2]
  linarith only [mul_le_mul_of_nonneg_left z mp,hi,large]

end CernyCutAverage
