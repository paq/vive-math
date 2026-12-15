module

public import Cerny.SceneModel

/-!
# Multiple constraints imposed on a single core

Time y is measured in units of 1−c², and d is the time required for one
neighborhood removal. R j is the minimum rank of a return map to the core
realizable in j rounds of time, divided by the core size. The same sequence R
is used for every independent set.
-/

@[expose] public section

namespace CernyBudget

def delay (c : ℚ) := (c^2/2+1/10^14)/tail c

/-- Lower-bound witness for the last time at which an independent set exceeds 1/3 of the core. -/
def Witness (D : ℚ → ℚ → Prop) (c y : ℚ) : Prop :=
  ∃ x t, D x t ∧ y ≤ height c t ∧ (1-c)*(1/3+1/10^8) < 1-x

structure Rule (D : ℚ → ℚ → Prop) (e c : ℚ) (R : ℕ → ℚ) extends Model D e c where
  small : c ≤ 1/2
  nonnegative : ∀ j, 0 ≤ R j
  initial : R 0 ≤ 1
  mono : Antitone R
  remove : ∀ y, Witness D c y → ∀ j : ℕ, (j:ℚ)*delay c ≤ y →
    ∀ i : ℕ, i < j → ∀ z : ℚ, 0 ≤ z → z ≤ 2*(y-j*delay c) → z ≤ R i →
      z*(2*(R i-(1/2-y+j*delay c))-z) ≤ R i*(R i-R (i+1)) + 1/10^20
  occupy : ∀ x t, D x t → ∀ j : ℕ, ∀ y, (j:ℚ)*delay c ≤ y → y ≤ 1/6 →
    y ≤ height c t → 1-x ≤ (1-c)*(1/3+(6*R j-2)*(1/6-y)+1/10^8)

variable {D : ℚ → ℚ → Prop} {e c u y b h r M T : ℚ} {R : ℕ → ℚ} {i j : ℕ}

theorem Model.delay_pos (p : Model D e c) : 0 < delay c :=
  div_pos (by positivity) p.tail_pos

theorem Rule.range (f : Rule D e c R) {x t : ℚ} (h : D x t)
    (gt : (1-c)*(1/3+1/10^8) < 1-x) : height c t < 1/6 := by
  by_contra! neg
  have b := f.curve x t h (by linarith)
  linarith only [gt,b,mul_le_mul_of_nonneg_left neg (sub_nonneg.mpr f.lt.le),f.lt]

theorem Rule.gap (_f : Rule D e c R) (none : ¬Witness D c u)
    {x t : ℚ} (need : D x t) (high : u ≤ height c t) :
    1-x ≤ (1-c)*(1/3+1/10^8) :=
  le_of_not_gt fun big => none ⟨x,t,need,high,big⟩

def middle (y : ℚ) := y*(1/6-y/2)

theorem Rule.ceiling (f : Rule D e c R) (none : ¬Witness D c u)
    (lo : 0 ≤ u) (up : u ≤ 1/6) :
    Area D e c r u (1/2) (1/9-u/3+1/10^8) := by
  have p := f.toModel.line (r := r) (A := 1/3+1/10^8) (B := 0) up le_rfl (by norm_num)
    (fun _ _ _ need _ lt _ hi => by rw [zero_mul,sub_zero]; exact f.gap none need (lt.le.trans hi))
  have q := f.toModel.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/6) le_rfl (by norm_num)
  refine (p.add q up (by norm_num)).le f.lt.le ?_
  linarith only [lo]

theorem Rule.basic (f : Rule D e c R) (none : ¬Witness D c u)
    (lo : 0 ≤ u) (up : u ≤ 1/6) :
    Area D e c r 0 (1/2) (1/9+middle u+1/10^8) := by
  have p := f.toModel.triangle (r := r) le_rfl (by linarith : u ≤ 1/2) lo
  refine (p.add (f.ceiling none lo up) lo (by linarith)).le f.lt.le ?_
  unfold middle
  linarith

theorem Rule.improved (f : Rule D e c R) (none : ¬Witness D c u)
    (low : 0 ≤ b) (hi : b ≤ u) (up : u ≤ 1/6) (startTime : j*delay c ≤ b)
    (rank : R j ≤ r) (hr : 1/3 ≤ r) :
    Area D e c r 0 (1/2) (1/9+(6*r-2)*(middle u+b^2/2)+2/10^8) := by
  have line := f.toModel.line (r := r) (A := r+1/10^8) (B := 6*r-2) hi
    (by linarith) (by linarith only [mul_le_mul_of_nonneg_left up (by linarith : 0 ≤ 6*r-2)]) (by
        intro x t _ need y lt le high
        have yb := le.trans up
        have fit := f.occupy _ _ need j y (startTime.trans lt.le) yb high
        refine fit.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr f.lt.le))
        linarith only [mul_le_mul_of_nonneg_right rank (sub_nonneg.mpr yb)])
  have p := (f.toModel.flat low (show 0 ≤ r by linarith)).add line low hi
  refine (p.add (f.ceiling none (low.trans hi) up) (low.trans hi) (by linarith)).le f.lt.le ?_
  unfold middle
  linarith only [up,hi,low]

end CernyBudget
