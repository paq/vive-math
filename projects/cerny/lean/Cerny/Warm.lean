module

public import Cerny.Level

/-!
# Updating initial bounds on the minimum rank

In the first few stages, combine counting internal edges over all states with
counting them outside an independent set, tracking the rounding direction of
integer division. This prevents rational denominators from growing at each
iteration in the subsequent interval verification.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

variable {a δ s q z : ℚ} {i : ℕ}

theorem Protected.step_bound (f : Protected D e c R g) (wit : Witness D c a)
    (paid : (i+1:ℚ)*delay c ≤ a) (size : R i ≤ s)
    (time : q ≤ a-(i+1:ℚ)*delay c)
    (non : 0 ≤ z) (lo : z ≤ 2*q) (half : 2*z ≤ s) :
    1/3 ≤ s ∧ s*R (i+1) ≤ s^2-z*(2*(s-1/2+q)-z)+1/10^20 := by
  have endpt : a ≤ 1/6 := by
    obtain ⟨_,_,due,late,big⟩ := wit
    exact late.trans (f.toRule.range due big).le
  have low : 1/3 ≤ R i := by
    linarith only [f.low,f.stay i (by linarith only [paid,f.toRule.toModel.delay_pos,endpt])]
  have h : ((i+1:ℕ):ℚ)*delay c ≤ a := by push_cast; exact paid
  have term := mul_nonneg (show (0:ℚ) ≤ i+1 by positivity) f.toRule.toModel.delay_pos.le
  have rem := f.remove a wit (i+1) h i (by omega) z non (by push_cast; linarith)
    (by linarith only [lo,time,endpt,low,term])
  rw [Nat.cast_succ] at rem
  refine ⟨low.trans size,?_⟩
  have neg := f.mono (show i ≤ i+1 by omega)
  linarith only [rem,mul_le_mul_of_nonneg_left time non,
    mul_le_mul_of_nonneg_right size (sub_nonneg.mpr neg),
    mul_nonneg (sub_nonneg.mpr half) (sub_nonneg.mpr size)]

theorem Supported.adjust (f : Supported D e c R g) (lev : Level D c a r)
    (paid : (i+1:ℚ)*delay c ≤ a) (size : R i ≤ s)
    (time : q ≤ a-(i+1:ℚ)*delay c) (non : 0 ≤ z) (lo : z ≤ 2*q)
    (half : 2*z ≤ s) {v : ℚ} (factor : v = s ∨ 2*(s-r) ≤ v) (room : 2*z ≤ v) :
    1/3 ≤ s ∧ v*(s-R (i+1)) + 1/10^20 ≥ z*(2*(s-1/2+q)-z) := by
  obtain ⟨bound,step⟩ := f.step_bound lev.witness paid size time non lo half
  refine ⟨bound,?_⟩
  rcases factor with rfl|flim
  · linarith only [step]
  have finish : a ≤ 1/6 := by
    obtain ⟨_,_,due,late,big⟩ := lev.witness
    exact late.trans (f.toRule.range due big).le
  have shift : 0 ≤ (i+1:ℚ)*delay c :=
    mul_nonneg (by positivity) f.toRule.toModel.delay_pos.le
  have above : 1/3 ≤ R i := by
    linarith only [f.low,f.stay i (by linarith only [paid,f.toRule.toModel.delay_pos,finish])]
  have cap := (f.control a r lev i paid).warm z non
    (by linarith only [time,lo]) (by linarith only [time,lo,finish,shift,above])
  have coef : 2*(R i-r) ≤ v := by linarith only [size,flim]
  linarith only [cap,mul_le_mul_of_nonneg_left time non,
    mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr (f.mono (Nat.le_succ i))),
    mul_le_mul_of_nonneg_right room (sub_nonneg.mpr size)]

namespace Grid

/-- Choose the denominator from the image size and twice the complement of the
independent set; lower-bound it by 2z so the upper bound s can be substituted,
and by at least 1/100 for rounding. -/
def divisor (s h z : ℕ) := min s (max 6000000 (max (2*z) (2*s-2*h)))

/-- Use grid spacing 1/600000000, rounding the error up by one grid step at each stage. -/
def val (n : ℕ) : ℚ := n/600000000

def stepRankAt (s h q : ℕ) : ℕ :=
  let z := min (min (2*q) (s/2)) (s+q-300000000)
  let d := z*(2*(s+q)-600000000-z)/divisor s h z
  s+1-d

def warmAt (a δ h : ℕ) : ℕ → ℕ
  | 0 => 600000000
  | i+1 => stepRankAt (warmAt a δ h i) h (a-(i+1)*δ)

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val; positivity

private theorem divide (s q z v : ℕ) (lim : z ≤ s+q-300000000) :
    val (z*(2*(s+q)-600000000-z)/v)*val v ≤
      val z*(2*(val s-1/2+val q)-val z) := by
  by_cases h : s+q < 300000000
  · rw [show z = 0 by omega]
    simp [val]
  have left : 600000000 ≤ 2*(s+q) := by omega
  have right : z ≤ 2*(s+q)-600000000 :=
    Nat.le_sub_of_add_le (by omega)
  have raw := Nat.cast_le (α := ℚ) |>.mpr (Nat.div_mul_le_self
    (z*(2*(s+q)-600000000-z)) v)
  rw [Nat.cast_mul,Nat.cast_mul _ (2*(s+q)-600000000-z),Nat.cast_sub right,
    Nat.cast_sub left] at raw
  push_cast at raw
  unfold val
  linarith only [raw]

theorem warmAt_le (f : Supported D e c R g) {x w h : ℕ} (wit : Level D c (val x) (val h))
    (le : delay c ≤ val w) (paid : (i:ℚ)*val w ≤ val x) : R i ≤ val (warmAt x w h i) := by
  induction i with
  | zero => exact f.initial.trans (by norm_num [warmAt,val])
  | succ i ih =>
    rw [Nat.cast_succ] at paid
    have time := mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ i+1 by positivity)
    let s := warmAt x w h i
    let q := x-(i+1)*w
    let z := min (min (2*q) (s/2)) (s+q-300000000)
    let d := z*(2*(s+q)-600000000-z)/divisor s h z
    have size : R i ≤ val s := ih (by linarith only [paid,val_nonneg w])
    have eq : val q = val x-(i+1:ℚ)*val w := by
      have ok : (i+1)*w ≤ x := by
        unfold val at paid
        have raw : (i+1:ℚ)*w ≤ x := by linarith only [paid]
        exact_mod_cast raw
      unfold val q
      rw [Nat.cast_sub ok,Nat.cast_mul,Nat.cast_succ]
      ring
    have zz : val z ≤ 2*val q := by
      have v := val_mono (show z ≤ 2*q by unfold z; omega)
      simpa [val,mul_div_assoc] using v
    have half : 2*val z ≤ val s := by
      have v := val_mono (show 2*z ≤ s by unfold z; omega)
      simpa [val,mul_div_assoc] using v
    have room : 2*val z ≤ val (divisor s h z) := by
      have v := val_mono (show 2*z ≤ divisor s h z by unfold z divisor; omega)
      simpa [val,mul_div_assoc] using v
    have factor : val (divisor s h z) = val s ∨ 2*(val s-val h) ≤ val (divisor s h z) := by
      by_cases he : divisor s h z = s
      · exact Or.inl (congrArg val he)
      right
      have v := Nat.cast_le (α := ℚ) |>.mpr (show 2*s ≤ divisor s h z + 2*h by
        unfold divisor at *; omega)
      push_cast at v
      unfold val
      linarith only [v]
    obtain ⟨low,step⟩ := f.adjust wit (time.trans paid) size
      (by linarith only [eq,time]) (val_nonneg z) zz half factor room
    have dp : 1/100 ≤ val (divisor s h z) := by
      have a : 6000000 ≤ s := by
        unfold val at low
        exact_mod_cast (show (6000000:ℚ) ≤ s by linarith only [low])
      exact (show 1/100 ≤ val 6000000 by norm_num [val]).trans
        (val_mono (by unfold divisor; omega))
    have round : val s + 1/600000000 ≤ val (s+1-d)+val d := by
      have r := Nat.cast_le (α := ℚ) |>.mpr (show s+1 ≤ s+1-d+d by omega)
      rw [Nat.cast_add,Nat.cast_add, Nat.cast_one] at r
      unfold val
      linarith only [r]
    change R (i+1) ≤ val (s+1-d)
    have div := divide s q z (divisor s h z) (min_le_right _ _)
    change val d*val (divisor s h z) ≤ _ at div
    apply le_of_mul_le_mul_left _ (show 0 < val (divisor s h z) by linarith only [dp])
    linarith only [step,div,dp,mul_le_mul_of_nonneg_left round (val_nonneg (divisor s h z))]

def stepRank (s q : ℕ) : ℕ :=
  let z := min (min (2*q) (s/2)) (s+q-300000000)
  let d := z*(2*(s+q)-600000000-z)/s
  s+1-d

def warm (a δ : ℕ) : ℕ → ℕ
  | 0 => 600000000
  | i+1 => stepRank (warm a δ i) (a-(i+1)*δ)

theorem warm_le (f : Protected D e c R g) {x w : ℕ} (wit : Witness D c (val x))
    (le : delay c ≤ val w) (paid : (i:ℚ)*val w ≤ val x) : R i ≤ val (warm x w i) := by
  induction i with
  | zero => exact f.initial.trans (by norm_num [warm,val])
  | succ i ih =>
    rw [Nat.cast_succ] at paid
    have time := mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ i+1 by positivity)
    let s := warm x w i
    let q := x-(i+1)*w
    let z := min (min (2*q) (s/2)) (s+q-300000000)
    let d := z*(2*(s+q)-600000000-z)/s
    have size : R i ≤ val s := ih (by linarith only [paid,val_nonneg w])
    have eq : val q = val x-(i+1:ℚ)*val w := by
      have ok : (i+1)*w ≤ x := by
        unfold val at paid
        have raw : (i+1:ℚ)*w ≤ x := by linarith only [paid]
        exact_mod_cast raw
      unfold val q
      rw [Nat.cast_sub ok,Nat.cast_mul,Nat.cast_succ]
      ring
    have zz : val z ≤ 2*val q := by
      have v := val_mono (show z ≤ 2*q by unfold z; omega)
      simpa [val,mul_div_assoc] using v
    have half : 2*val z ≤ val s := by
      have v := val_mono (show 2*z ≤ s by unfold z; omega)
      simpa [val,mul_div_assoc] using v
    obtain ⟨low,step⟩ := f.step_bound wit (time.trans paid) size
      (by linarith only [eq,time]) (val_nonneg z) zz half
    have round : val s + 1/600000000 ≤ val (s+1-d)+val d := by
      have r := Nat.cast_le (α := ℚ) |>.mpr (show s+1 ≤ s+1-d+d by omega)
      rw [Nat.cast_add,Nat.cast_add, Nat.cast_one] at r
      unfold val
      linarith only [r]
    change R (i+1) ≤ val (s+1-d)
    have div := divide s q z s (min_le_right _ _)
    change val d*val s ≤ _ at div
    apply le_of_mul_le_mul_left _ (show 0 < val s by linarith only [low])
    linarith only [step,div,low,mul_le_mul_of_nonneg_left round (val_nonneg s)]

end Grid
end CernyBudget
