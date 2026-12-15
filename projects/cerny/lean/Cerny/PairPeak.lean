module

public import Cerny.PairLine

/-!
# Cost Estimate for Defect Rates At Least One Third

Integrate the quadratic bound over width 7/120 starting from height b where common neighborhoods
appear. Fixing the width makes the integral linear in b, splitting the cost for suffix rank g
into a cubic at g = 1 minus a nonnegative reduction.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}


def curveArea (b : ℚ) := 2406227/20736000+7*b/120+1/10^9

theorem Model.weight_area (f : Model D e c) (h : 1/16 ≤ b) (pay : WeightCurve D c b) :
    Area D e c r 0 (1/2) (curveArea b) := by
  rcases le_total (1/6:ℚ) b with large|small
  · apply (f.triangle le_rfl le_rfl (by norm_num)).le f.lt.le
    unfold curveArea
    linarith only [large]
  let w := b+7/120
  have lo : 0 ≤ b := by linarith only [h]
  have cross : b ≤ w := by unfold w; linarith
  have hi : w ≤ 1/4 := by unfold w; linarith only [small]
  have up : w ≤ 1/2 := by linarith only [hi]
  have initial := f.triangle (r := r) le_rfl (small.trans (by norm_num)) lo
  have mid := f.quadratic (r := r) (A := CernyBudget.curve (7/120)+1/10^9)
    (B := 23/36-9/2*(7/120)) (F := 9/4) cross
    (by norm_num [CernyBudget.curve]) (by norm_num) (by norm_num) (fun x t due y lt le late => by
      apply (pay x t due y lt le (le.trans hi) late).trans_eq
      unfold CernyBudget.curve w
      ring)
  have last := f.triangle (r := r) (lo.trans cross) le_rfl up
  apply ((initial.add mid lo cross).add last (lo.trans cross) up).le f.lt.le
  unfold curveArea integral CernyBudget.curve w
  linarith

def curveCost (c : ℚ) := (1-c)*(2406227+8566573*c^2)/20736000

theorem curve_cap (lo : 1/3 ≤ c) (_hi : c ≤ 1/2) :
    curveCost c ≤ 109872535/10^9 := by
  let v : ℚ := 465555033/10^9
  have pos : 0 ≤ c+2*v-1 := by unfold v; linarith only [lo]
  have tangent := mul_nonneg (sq_nonneg (c-v)) pos
  unfold curveCost
  unfold v at tangent
  linarith only [tangent,lo,_hi]

theorem Model.curve_eq (f : Model D e c) (g : ℚ) :
    total c g (curveArea (pivot c g)) =
    curveCost c + (1-c)*((1-g)*(7-127*c^2)/240+g/10^7+tail c*(1226/10^9)) := by
  have eq : base c*tail c = c^2/2 := div_mul_cancel₀ _ f.tail_pos.ne'
  have aux := congrArg (fun z => (1-c)*z) eq
  unfold total curveArea pivot curveCost head
  unfold tail at aux ⊢
  linarith only [aux]

theorem Protected.curve_price (f : Protected D e c R g) (h : 1/3 ≤ c)
    (pay : WeightCurve D c (pivot c g)) : Covers D e c g (109874/10^6) := by
  have area := f.toRule.toModel.weight_area (r := g) (f.pivot_lower h) pay
  refine ⟨g,_,le_rfl,by linarith only [f.low],area,?_⟩
  have sq := pow_le_pow_left₀ f.pos f.small 2
  have low := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/3) h 2
  have fee := mul_nonneg (show 0 ≤ 1+1/10^16-g by linarith only [f.initial_cap])
    (show 0 ≤ 127*c^2-7 by linarith only [low])
  have b : (1-g)*(7-127*c^2)/240+g/10^7+tail c*(1226/10^9) ≤ 14/10^7 := by
    unfold tail
    linarith only [fee,f.initial_cap,sq,low]
  rw [f.toRule.toModel.curve_eq]
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr f.lt.le),
    curve_cap h f.small,h]

end CernyBudget
