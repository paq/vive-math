module

public import Cerny.Pricing
public import Cerny.SharedArea
public import Cerny.Warm

/-!
# Checking a suffix-rank interval at its endpoints only

For an initial rank g, we choose k guaranteeing an area reduction.
If k can be chosen at two values of g, linear interpolation suffices in between,
because both the necessary condition from rank decrease and the sufficient condition
from area are affine in g and k. A particularly strong decrease is needed when g is large.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

namespace Grid

variable {L U a δ P w s q θ G β g₀ k₀ k₁ : ℚ} {i m n : ℕ}

/-- The three inequalities needed to verify k for a given g. -/
def Endpoint (β L U b h z δ P w s q θ : ℚ) (i m n : ℕ) (g k : ℚ) : Prop :=
  k ≤ 1/2 ∧ advance i m δ P w s k < required β g q n ∧
    price L U g (combined b h z δ P w s θ i m g k) ≤ goal
  deriving Decidable

set_option maxHeartbeats 1200000 in
theorem interpolate (low : g₀ < g) (high : g ≤ G)
    (left : Endpoint β L U b h z δ P w s q θ i m n g₀ k₀)
    (right : Endpoint β L U b h z δ P w s q θ i m n G k₁) :
    ∃ k, Endpoint β L U b h z δ P w s q θ i m n g k := by
  obtain ⟨upper₀,rank₀,cost₀⟩ := left
  obtain ⟨upper₁,rank₁,cost₁⟩ := right
  let t := (g-g₀)/(G-g₀)
  have pos := sub_pos.mpr (low.trans_le high)
  have gt : 0 < t := div_pos (sub_pos.mpr low) pos
  have le : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  have non := sub_nonneg.mpr le
  have eq : g = (1-t)*g₀+t*G := by
    have mult : t*(G-g₀) = g-g₀ := div_mul_cancel₀ _ pos.ne'
    linarith only [mult]
  refine ⟨(1-t)*k₀+t*k₁,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left upper₀ non,mul_le_mul_of_nonneg_left upper₁ gt.le]
  · rw [eq]
    unfold advance required at *
    linarith only [mul_le_mul_of_nonneg_left rank₀.le non,mul_lt_mul_of_pos_left rank₁ gt]
  rw [eq]
  have affine : price L U ((1-t)*g₀+t*G)
      (combined b h z δ P w s θ i m ((1-t)*g₀+t*G) ((1-t)*k₀+t*k₁)) =
      (1-t)*price L U g₀ (combined b h z δ P w s θ i m g₀ k₀) +
      t*price L U G (combined b h z δ P w s θ i m G k₁) := by
    unfold price combined sharedArea bendArea earlyArea gain advance
    ring
  rw [affine]
  linarith only [mul_le_mul_of_nonneg_left cost₀ non,mul_le_mul_of_nonneg_left cost₁ gt.le]

/-- Obtain an upper bound on one step's delay from the right endpoint U of the interval. -/
theorem delay_le (f : Model D e c) (high : c ≤ U) (small : U ≤ 1/2)
    (bound : delay U ≤ δ) : delay c ≤ δ := by
  have sq := pow_le_pow_left₀ f.pos high 2
  have pos : 0 < tail U := by
    unfold tail
    linarith only [pow_le_pow_left₀ (f.pos.trans high) small 2]
  refine le_trans ?_ bound
  exact (div_le_div_of_nonneg_right
    (by linarith only [sq] : c^2/2+1/10^14 ≤ U^2/2+1/10^14) f.tail_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) pos (sub_le_sub_left sq _))

/-- Even after advancing m steps via singleton fibers, n steps' worth of rank must remain. -/
theorem use_endpoint (f : Repeated D e c R g)
    (low : 0 ≤ L) (lc : L ≤ c) (cu : c ≤ U)
    (wit : Witness D c a) (none : ¬Witness D c b)
    (le : delay c ≤ δ) (initial : R i ≤ s)
    (lo : 0 ≤ h) (hu : h ≤ b) (last : b ≤ 1/6) (up : b ≤ 1/4-z) (hz : 0 ≤ z)
    (step : δ < a) (time : ((i:ℚ)+m)*δ ≤ 1/4-z)
    (paid : n = 0 ∨ ((↑(i+m):ℚ)+n)*δ ≤ a)
    (strength : Admissible g β) (bal : Balanced b z δ ((1-2*(a-δ))^m) θ i m)
    (endpt : Endpoint β L U b h z δ ((1-2*(a-δ))^m) (δ/(2*(a-δ))) s
      (squares (a-(↑(i+m)+n:ℚ)*δ) δ n) θ i m n g k) :
    Covers D e c g goal := by
  let p := 2*(a-δ)
  have pos := f.toRule.toModel.delay_pos.le
  have late : a ≤ 1/6 := by
    obtain ⟨_,_,due,high,big⟩ := wit
    exact high.trans (f.toRule.range due big).le
  have pp : 0 < p := by unfold p; linarith
  have done := f.toProtected.remainder wit strength le (i := i+m) (by
    rw [Nat.cast_add]
    linarith only [time,hz]) paid
  obtain ⟨_,rank,cost⟩ := endpt
  have sub := f.single a wit p pp.le (by unfold p; linarith)
  obtain ⟨k',inputs⟩ := sub (1/4-z) ((lo.trans hu).trans up)
  have ps : p ≤ 1 := by unfold p; linarith only [pos,le,late]
  have a₀ := inputs.iterate le pos pp.le ps
    (show p*(δ/p) ≤ δ by rw [mul_div_cancel₀ _ pp.ne']) initial time
  have below : k ≤ k' := by
    by_contra! bad
    have small := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (sub_nonneg.mpr ps) (sub_le_self _ pp.le) (n := m))
      (sub_nonneg.mpr bad.le)
    change advance i m δ ((1-p)^m) (δ/p) s k < _ at rank
    unfold advance at a₀ rank
    linarith only [a₀,rank,done,small]
  have gp : 0 ≤ g := by linarith only [f.low]
  have cover := inputs.combined_area f.toRule f.curved none gp le lo hu up hz last a₀ bal
  exact f.toRule.toModel.cover low lc cu le_rfl gp (cover.le f.lt.le (bal.mono below)) cost

end Grid
end CernyBudget
