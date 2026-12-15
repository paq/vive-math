module

public import Cerny.Arc

/-!
# Iterating rank drops

Given a witness at time a, we can repeatedly apply a decrease proportional to the square
of the remaining time. The recurrence using singleton fibers starts at an arbitrary intermediate
step i. We then bound M steps of decrease and apply the quadratic bound again on the remaining time.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

variable {a d p δ P w s G β : ℚ} {i j m : ℕ}

/-- Sum of a quadratic function along an arithmetic progression, measured from the final time. -/
def squares (t δ : ℚ) (m : ℕ) : ℚ :=
  m*(6*t^2 + 6*(m-1:ℚ)*t*δ + (m-1:ℚ)*(2*m-1)*δ^2)/6

theorem squares_succ (t δ : ℚ) (m : ℕ) :
    squares t δ (m+1) = squares t δ m + (t+m*δ)^2 := by
  unfold squares
  push_cast
  ring

theorem squares_nonneg (t δ : ℚ) (m : ℕ) : 0 ≤ squares t δ m := by
  induction m with
  | zero => simp [squares]
  | succ m ih => rw [squares_succ]; exact add_nonneg ih (sq_nonneg _)

/-- Replace the time unit by a conservative upper bound δ on the actual delay. -/
theorem Protected.steps (f : Protected D e c R g) (wit : Witness D c a)
    (strength : Admissible g β) (le : delay c ≤ δ) (paid : ((i:ℚ)+m)*δ ≤ a) :
    β*(3*g-1)*squares (a-(i+m:ℚ)*δ) δ m ≤ R i-R (i+m)+m/10^8 := by
  induction m generalizing i with
  | zero => simp [squares]
  | succ m ih =>
    push_cast at paid ⊢
    have pos := f.toRule.toModel.delay_pos.le.trans le
    have reach : (i+1:ℚ)*delay c ≤ a := by
      linarith only [paid,mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ i+1 by positivity),
        mul_nonneg (Nat.cast_nonneg m) pos]
    have l := f.force a wit i reach β strength
    have sq := pow_le_pow_left₀ (by
      linarith only [paid,mul_nonneg (Nat.cast_nonneg m) pos] :
        0 ≤ a-(i+1:ℚ)*δ)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left le (by positivity)) a) 2
    have one := (mul_le_mul_of_nonneg_left sq (mul_nonneg (by linarith only [strength.1]) (by linarith only [f.low] : 0 ≤ 3*g-1) : 0 ≤ β*(3*g-1))).trans l
    have many := ih (i := i+1) (by push_cast; linarith only [paid])
    rw [Nat.cast_succ,show (i:ℚ)+1+m = i+(m+1:ℚ) by ring,
      show i+1+m = i+(m+1) by omega] at many
    rw [squares_succ]
    linarith only [one,many]

/-- Even at an intermediate time, the subsequent rank decreases yield a lower bound. -/
def required (β g q : ℚ) (m : ℕ) :=
  g + β*(3*g-1)*q - m/10^8 - 1/10^16

theorem Protected.later (f : Protected D e c R g) (wit : Witness D c a)
    (strength : Admissible g β) (le : delay c ≤ δ) (paid : ((i:ℚ)+m)*δ ≤ a) :
    required β g (squares (a-(i+m:ℚ)*δ) δ m) m ≤ R i := by
  have lt : a ≤ 1 := by
    obtain ⟨_,_,due,late,big⟩ := wit
    exact late.trans ((f.toRule.range due big).le.trans (by norm_num))
  have h := f.stay (i+m) (by
    rw [Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans (paid.trans lt))
  unfold required
  linarith only [h,f.steps wit strength le paid]

/-- For m = 0, this is also used past the witness time a. -/
theorem Protected.remainder (f : Protected D e c R g) (wit : Witness D c a)
    (strength : Admissible g β) (le : delay c ≤ δ) (time : (i:ℚ)*δ ≤ 1) (paid : m = 0 ∨ ((i:ℚ)+m)*δ ≤ a) :
    required β g (squares (a-(i+m:ℚ)*δ) δ m) m ≤ R i := by
  rcases paid with rfl|h
  · simpa [required,squares,sub_le_iff_le_add] using
      f.stay i ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans time)
  exact f.later wit strength le h

/-- Upper bound after M steps of the recurrence, where P upper-bounds (1-p)^M. -/
def advance (i M : ℕ) (δ P w s k : ℚ) :=
  k+(i+M:ℚ)*δ-w + P*(s+w-k-i*δ) + M/10^20

theorem Inputs.iterate (f : Inputs D c d p R l k) (le : d ≤ δ) (pos : 0 ≤ d)
    (pn : 0 ≤ p) (small : p ≤ 1) (offset : p*w ≤ δ)
    (initial : R i ≤ s)
    (time : ((i:ℚ)+m)*δ ≤ l) :
    R (i+m) ≤ advance i m δ ((1-p)^m) w s k := by
  have dp := pos.trans le
  induction m with
  | zero => simpa [advance,add_sub_assoc,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
      using initial
  | succ m ih =>
    rw [Nat.cast_succ] at time
    have paid : (i+m:ℚ)*δ ≤ l := by linarith only [time,dp]
    have cut := f.step (i+m) (by
      rw [Nat.cast_add]
      exact (mul_le_mul_of_nonneg_left le (by positivity)).trans paid)
    rw [Nat.cast_add] at cut
    have first := mul_le_mul_of_nonneg_left (ih paid) (sub_nonneg.mpr small)
    unfold advance at first ⊢
    rw [Nat.cast_succ,pow_succ,← Nat.add_assoc i m 1]
    linarith only [first,cut,offset,mul_nonneg pn (Nat.cast_nonneg (α := ℚ) m),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
        (show (0:ℚ) ≤ i+m by positivity)) pn]

/-- Allows reusing the singleton-fiber condition arbitrarily often from a common witness. -/
structure Repeated (D : ℚ → ℚ → Prop) (e c : ℚ) (R : ℕ → ℚ) (g : ℚ)
    extends Protected D e c R g where
  curved : Curved D c
  single : ∀ a, Witness D c a → ∀ p, 0 ≤ p → p ≤ 2*(a-delay c) →
    Progress D c (delay c) p R

end CernyBudget
