module

public import Cerny.Induced
public import Cerny.Iteration

/-!
# Iteration for a specified independent set fraction

Assume an independent set of fraction at least r survives at time a. Once the image fraction
of the return map falls to at most s, two bounds on internal edges determine the per-step rank
reduction rate. Fixing this coefficient bounds the remaining reduction by a sum of squares of an arithmetic progression.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c r g a δ s q z β : ℚ} {R : ℕ → ℚ} {i m : ℕ}

structure Supported (D : ℚ → ℚ → Prop) (e c : ℚ) (R : ℕ → ℚ) (g : ℚ)
    extends Repeated D e c R g where
  control : Control D c R g

def Allowed (g r s β : ℚ) : Prop :=
  Admissible g β ∨ (0 ≤ β ∧ β ≤ 20 ∧ s ≤ 2/3 ∧
    β*(s-r) ≤ 1 ∧ β*(1/4+s/2-r) ≤ 1)

theorem Allowed.nonnegative (h : Allowed g r s β) : 0 ≤ β := by
  rcases h with a|a
  · linarith only [a.1]
  exact a.1

theorem Supported.decrease (f : Supported D e c R g) (lev : Level D c a r)
    (strength : Allowed g r s β) (size : R i ≤ s) (paid : (i+1:ℚ)*delay c ≤ a) :
    β*(3*g-1)*(a-(i+1:ℚ)*delay c)^2 ≤ R i-R (i+1)+1/10^8 := by
  rcases strength with old|⟨non,up,lim,first,last⟩
  · exact f.force a lev.witness i paid β old
  have h := (f.control a r lev i paid).force (size.trans lim)
  have neg := sub_nonneg.mpr (f.mono (show i ≤ i+1 by omega))
  rcases le_total (1/2:ℚ) (R i) with big|small
  · have z := h 0 le_rfl (by norm_num) (by linarith only [big])
    have k := (mul_le_mul_of_nonneg_left (show R i-r ≤ s-r by linarith only [size]) non).trans first
    linarith only [mul_le_mul_of_nonneg_left z non,mul_le_mul_of_nonneg_right k neg,up]
  have z := h (1/2-R i) (sub_nonneg.mpr small)
    (by linarith only [f.nonnegative i]) (by linarith)
  have k := (mul_le_mul_of_nonneg_left
    (show 1/4+R i/2-r ≤ 1/4+s/2-r by linarith only [size]) non).trans last
  linarith only [mul_le_mul_of_nonneg_left z non,mul_le_mul_of_nonneg_right k neg,up]

theorem Supported.level_steps (f : Supported D e c R g) (wit : Level D c a r)
    (strength : Allowed g r s β) (size : R i ≤ s) (le : delay c ≤ δ) (paid : ((i:ℚ)+m)*δ ≤ a) :
    β*(3*g-1)*squares (a-(i+m:ℚ)*δ) δ m ≤ R i-R (i+m)+m/10^8 := by
  induction m generalizing i with
  | zero => simp [squares]
  | succ m ih =>
    push_cast at paid ⊢
    have pos := f.toRule.toModel.delay_pos.le.trans le
    have reach : (i+1:ℚ)*delay c ≤ a := by
      linarith only [paid,mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ i+1 by positivity),
        mul_nonneg (Nat.cast_nonneg m) pos]
    have l := f.decrease wit strength size reach
    have sq := pow_le_pow_left₀ (by
      linarith only [paid,mul_nonneg (Nat.cast_nonneg m) pos] :
        0 ≤ a-(i+1:ℚ)*δ)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left le (by positivity)) a) 2
    have one := (mul_le_mul_of_nonneg_left sq (mul_nonneg (by linarith only [strength.nonnegative]) (by linarith only [f.low] : 0 ≤ 3*g-1) : 0 ≤ β*(3*g-1))).trans l
    have many := ih (i := i+1) ((f.mono (Nat.le_succ i)).trans size) (by push_cast; linarith only [paid])
    rw [Nat.cast_succ,show (i:ℚ)+1+m = i+(m+1:ℚ) by ring,
      show i+1+m = i+(m+1) by omega] at many
    rw [squares_succ]
    linarith only [one,many]

theorem Supported.level_later (f : Supported D e c R g) (wit : Level D c a r)
    (strength : Allowed g r s β) (size : R i ≤ s) (le : delay c ≤ δ) (paid : ((i:ℚ)+m)*δ ≤ a) :
    required β g (squares (a-(i+m:ℚ)*δ) δ m) m ≤ R i := by
  have lt : a ≤ 1 := by
    obtain ⟨_,_,due,late,big⟩ := wit.witness
    exact late.trans ((f.toRule.range due big).le.trans (by norm_num))
  have h := f.stay (i+m) (by
    rw [Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans (paid.trans lt))
  unfold required
  linarith only [h,f.level_steps wit strength size le paid]

/-- For m = 0, this is also used past the witness time a. -/
theorem Supported.level_remainder (f : Supported D e c R g) (wit : Level D c a r)
    (strength : Allowed g r s β) (size : R i ≤ s) (le : delay c ≤ δ) (time : (i:ℚ)*δ ≤ 1) (paid : m = 0 ∨ ((i:ℚ)+m)*δ ≤ a) :
    required β g (squares (a-(i+m:ℚ)*δ) δ m) m ≤ R i := by
  rcases paid with rfl|h
  · simpa [required,squares,sub_le_iff_le_add] using
      f.stay i ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans time)
  exact f.level_later wit strength size le h

/-- Choice of coefficient; the smaller s is, the less room there is to count edges inside the image. -/
def speed (s r : ℚ) :=
  if s ≤ 2/3 then max 4 (1/(max (1/20) (max s (1/4+s/2)-r))) else 4

theorem speed_allowed (s r g : ℚ) : Allowed g r s (speed s r) := by
  unfold speed
  split
  next small =>
    rw [max_def 4]
    split
    next use =>
      let l := max (1/20:ℚ) (max s (1/4+s/2)-r)
      have u : 1/20 ≤ l := le_max_left _ _
      have b : 0 < l := by linarith only [u]
      have v := max_le_iff.mp (show max s (1/4+s/2) ≤ l+r by
        linarith only [show max s (1/4+s/2)-r ≤ l from le_max_right _ _])
      refine Or.inr ⟨div_nonneg zero_le_one b.le,(div_le_iff₀ b).mpr (by linarith only [u]),
        small,?_,?_⟩
      · rw [div_mul_eq_mul_div,div_le_iff₀ b]
        linarith only [v.1]
      rw [div_mul_eq_mul_div,div_le_iff₀ b]
      linarith only [v.2]
    exact Or.inl (base_admissible _)
  exact Or.inl (base_admissible _)

end CernyBudget
