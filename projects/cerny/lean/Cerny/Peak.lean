module

public import Cerny.Pricing
public import Cerny.Warm

/-!
# Extremal Value for Defect Rates At Least One Third

Let d be the neighborhood-avoidance time and u the last time independent sets can exceed 1/3.
For suffix rank ratio g, one needs 2(u−d) ≤ 1−g. The main cost term is maximized at
g = 1, u = d, with the deficit written as an explicit nonnegative identity.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}


def base (c : ℚ) := (c^2/2)/tail c

def peak (c : ℚ) := (8+26*c^2-43*c^4)/(72*(1+c))

def penalty (c : ℚ) := (10*c^2-1)/12
def slope (c : ℚ) := (1-4*c^2)/12

theorem peak_cap (lo : 1/3 ≤ c) :
    peak c ≤ 110173757811/10^12 := by
  let v : ℚ := 446004842754/10^12
  have cp : 0 ≤ c := by linarith
  have vp : 0 ≤ v := by unfold v; positivity
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/3) lo 2
  have pos : 0 ≤ 43*(c^2+2*c*v+3*v^2)-26 := by
    have t := mul_le_mul_of_nonneg_right lo vp
    unfold v at *
    linarith only [t,sq]
  have tangent := mul_nonneg (sq_nonneg (c-v)) pos
  unfold peak
  rw [div_le_iff₀ (by positivity)]
  unfold v at tangent
  linarith only [tangent,lo]

theorem Model.balance (f : Model D e c) (g u : ℚ) :
    total c g (1/9+middle u+1/10^8) +
      (1-c)*(penalty c*(1-g) + tail c*(u-base c)^2/2) =
    peak c + (1-c)*(g/10^7 + tail c/10^8 + slope c*(g-1+2*(u-base c))) := by
  have p := f.tail_pos
  have q : 0 < 1+c := by linarith only [f.pos]
  unfold total head middle base peak slope penalty
  field_simp
  unfold tail
  ring

theorem Protected.small_shift (f : Protected D e c R g) :
    delay c ≤ base c + 2/10^14 := by
  have sq := pow_le_pow_left₀ f.pos f.small 2
  unfold base delay
  rw [add_div]
  apply add_le_add le_rfl
  rw [div_le_iff₀ f.toRule.toModel.tail_pos]
  unfold tail
  linarith only [sq]

theorem Protected.initial_cap (f : Protected D e c R g) : g ≤ 1+1/10^16 := by
  have h := f.stay 0 (by norm_num)
  linarith only [h,f.initial]

theorem Protected.late_cost (f : Protected D e c R g) (hit : Witness D c u)
    (pay : delay c ≤ u) : g+2*(u-delay c) ≤ 1+2/10^16 := by
  have up : u ≤ 1/6 := by
    obtain ⟨_,_,due,late,big⟩ := hit
    exact late.trans (f.toRule.range due big).le
  have d := f.toRule.toModel.delay_pos
  have next := f.step_bound hit (i := 0) (by push_cast; linarith only [pay]) f.initial
    (q := u-delay c) (by push_cast; linarith) (z := 2*(u-delay c))
    (by linarith only [pay]) le_rfl (by linarith only [d,up])
  have stay := f.stay 1 (by push_cast; linarith only [pay,up])
  linarith only [next.2,stay]

theorem Protected.stop (f : Protected D e c R g) :
    ∃ u, 0 ≤ u ∧ u ≤ 1/6 ∧ ¬Witness D c u ∧ g-1+2*(u-base c) ≤ 1/10^12 := by
  let x := base c + (1-g+1/10^12)/2
  have pay : delay c ≤ x := by unfold x; linarith only [f.initial_cap,f.small_shift]
  have xp : 0 ≤ x := f.toRule.toModel.delay_pos.le.trans pay
  rcases le_total (1/6 : ℚ) x with ge|lt
  · exact ⟨1/6,by norm_num,le_rfl,f.toRule.no_late,by unfold x at ge; linarith only [ge]⟩
  refine ⟨x,xp,lt,?_,by unfold x; linarith⟩
  intro hit
  have h := f.late_cost hit pay
  unfold x at h
  linarith only [h,f.small_shift]

theorem Protected.price (f : Protected D e c R g)
    (endpt : g-1+2*(u-base c) ≤ 1/10^12) :
    total c g (1/9+middle u+1/10^8) +
      (1-c)*(penalty c*(1-g) + tail c*(u-base c)^2/2) ≤ peak c + 111/10^9 := by
  have sq := pow_le_pow_left₀ f.pos f.small 2
  have sp : 0 ≤ slope c := by unfold slope; linarith only [sq]
  have su : slope c ≤ 1 := by unfold slope; linarith only [sq_nonneg c]
  have e := mul_le_mul_of_nonneg_left endpt sp
  have err : g/10^7 + tail c/10^8 + slope c*(g-1+2*(u-base c)) ≤ 111/10^9 := by
    unfold tail
    linarith only [f.initial_cap,sq_nonneg c,su,e]
  rw [f.toRule.toModel.balance]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left err (sub_nonneg.mpr f.lt.le)).trans
    (mul_le_of_le_one_left (by norm_num) (sub_le_self _ f.pos)))

end CernyBudget
