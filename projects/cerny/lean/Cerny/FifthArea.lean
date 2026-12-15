module

public import Cerny.FifthClip
public import Cerny.Arc

/-!
# Using the same return map before and after 1/4

After 1/4, we use the smaller of two linear expressions.
Splitting the integral at their intersection point yields an area reduction cubic in the width.
On the earlier interval, the switching point between the 3-state and 2-state bounds can be chosen freely.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c r a u v w z s l k : ℚ}

/-- Area reduction from 1/4 to 3/10. -/
def fifthGain (w z : ℚ) := (8/15-w)/160 - 5/24*(z-2/5)^3

theorem Model.fifth_area (f : Model D e c) (sav : Fifth D c u v)
    (base : 2/5 ≤ w) (left : v ≤ w) (right : u ≤ w+z) (lo : 2/5 ≤ z) (hi : z ≤ 1/2) :
    Area D e c r (1/4) (1/2) (1/32-fifthGain w z+1/10^9) := by
  let t := (1-z)/2
  have tl : 1/4 ≤ t := by unfold t; linarith
  have tu : t ≤ 3/10 := by unfold t; linarith
  have p := f.quadratic (r := r) tl (A := fifthLine (2*t-w) t)
    (B := 4+5*w-20*t) (F := 10) (by
      unfold fifthLine
      linarith only [tu,mul_nonneg (show 0 ≤ 3/2-5*t by linarith only [tu])
        (show 0 ≤ 1/5-(2*t-w) by linarith only [tu,base])])
    (by linarith only [base,tu]) (by norm_num) (by
      intro x T due y yl high late
      refine (sav x T due y yl.le (high.trans tu) late (2*y-w)
        (by unfold t at high; linarith only [high,right]) (by linarith only [left])).trans_eq ?_
      unfold fifthLine
      ring)
  have q := f.quadratic (r := r) tu (A := fifthLine (1-w-z) (3/10))
    (B := 1-5*(1-w-z)) (F := 0) (by unfold fifthLine; linarith)
    (by linarith) (by norm_num) (by
      intro x T due y yl high late
      refine (sav x T due y (tl.trans yl.le) high late (1-w-z)
        (by linarith only [right]) (by unfold t at yl; linarith only [yl,left])).trans_eq ?_
      unfold fifthLine
      ring)
  have fin := f.triangle (r := r) (by norm_num : (0:ℚ) ≤ 3/10) le_rfl (by norm_num)
  refine ((p.add q tl tu).add fin (by norm_num) (by norm_num)).le f.lt.le ?_
  unfold integral fifthLine fifthGain t
  linarith only

/-- Area reduction from time 1/6 to 1/4, obtained by integrating two quadratic expressions. -/
def earlierGain (k z a w : ℚ) :=
  (1/72-2*w^2)*(k-1/4) - 4/3*((1/12)^3-w^3) +
  (w/4-3*w^2/2)*(1/2-z) + w^2/4-2*w^3 - (w/2+3*w^2)*a

theorem Model.earlier_area (f : Model D e c) (sav : Saving D c (1/6) k) (other : Third D c z a)
    (kp : k ≤ 1/2) (pos : 0 ≤ z) (small : z ≤ 2/3) (non : 0 ≤ a)
    (lo : 0 ≤ w) (hi : w ≤ 1/12) :
    Area D e c r (1/6) (1/4) (7/288-earlierGain k z a w+1/10^9) := by
  let t := 1/4-w
  have tl : 1/6 ≤ t := by unfold t; linarith
  have tu : t ≤ 1/4 := by unfold t; linarith
  have p := f.quadratic (r := r) tl
    (A := parabola k t) (B := 2*(1-2*k)+8*(1/4-t)) (F := 4)
    (by
      unfold parabola
      linarith only [mul_nonneg (show 0 ≤ 1-k by linarith)
        (show 0 ≤ 1-4*t by linarith only [tu]),sq_nonneg t])
    (by linarith only [kp,tu]) (by norm_num) (by
      intro x T due y yl high late
      refine (sav x T due y yl.le (high.trans tu) late).trans_eq ?_
      unfold parabola
      ring)
  have q := f.quadratic (r := r) tu
    (A := tripleArc z a (1/4)) (B := 2-3*z+6*a) (F := 6)
    (by unfold tripleArc; linarith only [pos,non])
    (by linarith only [small,non]) (by norm_num) (by
      intro x T due y yl high late
      have low := tl.trans yl.le
      have line : 1-x ≤ (1-c)*tripleArc z a y := by
        rcases le_total (z+2*y) 1 with ok|ok
        · exact other x T due y low (by linarith only [high]) ok late
        refine (f.curve x T due (by linarith only [low,late])).trans
          (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr f.lt.le))
        unfold tripleArc
        linarith only [late,
          mul_nonneg (show 0 ≤ 1-3*(1/2-y) by linarith only [low]) (sub_nonneg.mpr ok),
          mul_nonneg (show 0 ≤ 3*(1/2-y)-1/2 by linarith only [high]) non]
      refine line.trans_eq ?_
      unfold tripleArc
      ring)
  refine (p.add q tl tu).le f.lt.le ?_
  unfold integral parabola tripleArc earlierGain t
  linarith only

end CernyBudget
