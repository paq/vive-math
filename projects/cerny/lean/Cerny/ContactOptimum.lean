module

public import Cerny.ContactPrice
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.GCD.Basic

/-!
# Saddle point of the cubic coefficient using two lines

Choosing the width w after fixing the defect ratio c and rank ratio g yields
the same optimum as using a single width for all c, g. The same formula covers
both the leading-term case and the case with a fixed error in the
common-neighborhood bound.
-/

@[expose] public section

noncomputable section

namespace CernyContactOptimum

variable {r h η c g w x l u : ℝ}

/-- Let r be the upper bound on the rank ratio, h the shift in the line's
starting time there, and η the shift in the time origin. -/
def area (h w : ℝ) := 1/8-w/6+w^2/6+h*w

def slope (r h w : ℝ) := (r+w)/2-area h w

def cost (r h η c g w : ℝ) :=
  (1-c)*(g*η+(g+w)*c^2/2+(1-c^2)*(area h w+(r-g)*w/2))

def width (h c : ℝ) := 1/2-3*h-3*c^2/(2*(1-c^2))

def tangent (r h η c w : ℝ) := slope r h w*(2*c-3*c^2)-area h w-r*η

def critical (r h η x : ℝ) := tangent r h η x (width h x)

structure Peak (r h η x : ℝ) : Prop where
  rank : 1 ≤ r
  shift : 0 ≤ h
  small : h ≤ 1/10^4
  pos : 0 ≤ η
  low : 473/1000 ≤ x
  high : x ≤ 474/1000
  stop : critical r h η x = 0

theorem locate (hr : 1 ≤ r) (hh : 0 ≤ h) (hm : h ≤ 1/10^4) (he : 0 ≤ η)
    (hl : 473/1000 ≤ l) (hu : u ≤ 474/1000) (ord : l ≤ u)
    (left : 0 < critical r h η l) (right : critical r h η u < 0) :
    ∃ x, Peak r h η x ∧ l < x ∧ x < u := by
  have nz (c : ℝ) (hc : c ∈ Set.Icc l u) : 2*(1-c^2) ≠ 0 := by
    have l₀ := hl.trans hc.1
    have u₀ := hc.2.trans hu
    have q := pow_le_pow_left₀ (by linarith : 0 ≤ c) u₀ 2
    linarith
  have cont : ContinuousOn (critical r h η) (Set.Icc l u) := by
    unfold critical tangent slope area width
    fun_prop (disch := exact nz)
  obtain ⟨x,⟨a,b⟩,hx⟩ := intermediate_value_Icc' ord cont ⟨right.le,left.le⟩
  refine ⟨x,⟨hr,hh,hm,he,hl.trans a,b.trans hu,hx⟩,a.lt_of_ne ?_,b.lt_of_ne ?_⟩
  · rintro rfl
    exact left.ne hx.symm
  · rintro rfl
    exact right.ne hx

theorem Peak.range (p : Peak r h η x) : 1/3 ≤ x ∧ x ≤ 1/2 :=
  ⟨by linarith only [p.low],by linarith only [p.high]⟩

theorem Peak.fit (p : Peak r h η x) : 0 ≤ width h x ∧ width h x ≤ 1/12 := by
  have lx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 473/1000) p.low 2
  have ux := pow_le_pow_left₀ (by linarith only [p.low] : 0 ≤ x) p.high 2
  have pos : 0 < 2*(1-x^2) := by linarith only [ux]
  have a : (5:ℝ)/12 ≤ 3*x^2/(2*(1-x^2)) := by
    rw [le_div_iff₀ pos]
    linarith only [lx]
  have b : 3*x^2/(2*(1-x^2)) ≤ 49/100 := by
    rw [div_le_iff₀ pos]
    linarith only [ux]
  unfold width
  constructor <;> linarith only [a,b,p.shift,p.small]

theorem Peak.rising (p : Peak r h η x) : 3/8 ≤ slope r h (width h x) := by
  obtain ⟨a,b⟩ := p.fit
  have b₁ := mul_le_mul_of_nonneg_right p.small a
  have b₂ := mul_le_mul_of_nonneg_right b a
  unfold slope area
  linarith only [p.rank,a,b₁,b₂]

theorem move_rank (r h η c g w : ℝ) :
    cost r h η c r w - cost r h η c g w =
      (1-c)*(r-g)*(((1+w)*c^2-w)/2+η) := by
  unfold cost
  ring

theorem move_defect (r h η x c w : ℝ) :
    cost r h η x r w - cost r h η c r w =
      slope r h w*(c-x)^2*(c+2*x-1)+(x-c)*tangent r h η x w := by
  unfold cost tangent slope
  ring

theorem move_width (r h η c w : ℝ) (pos : 0 < 1-c^2) :
    cost r h η c r w - cost r h η c r (width h c) =
      (1-c)*(1-c^2)*(w-width h c)^2/6 := by
  unfold cost area width
  field_simp
  ring

def value (r h η x : ℝ) := cost r h η x r (width h x)

/-- The slack in the inequality measures how close the two parameters are to the extremum. -/
theorem Peak.upper (p : Peak r h η x) (lo : 1/3 ≤ c) (hi : c ≤ 1/2) (hg : g ≤ r) :
    cost r h η c g (width h x) + (c-x)^2/12 + (r-g)/125 ≤ value r h η x := by
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) lo 2
  have rw₀ : 1/54 ≤ ((1+width h x)*c^2-width h x)/2+η := by
    linarith only [p.pos,p.fit.2,
      mul_le_mul_of_nonneg_left sq (show 0 ≤ 1+width h x by linarith only [p.fit.1])]
  have rank := mul_le_mul
    (mul_le_mul_of_nonneg_right (by linarith only [hi] : 1/2 ≤ 1-c) (sub_nonneg.mpr hg))
    rw₀ (by norm_num) (mul_nonneg (by linarith only [hi]) (sub_nonneg.mpr hg))
  have prod := mul_le_mul
    (mul_le_mul_of_nonneg_right p.rising (sq_nonneg (c-x)))
    (by linarith only [lo,p.low] : 2/9 ≤ c+2*x-1) (by norm_num)
    (mul_nonneg (by linarith only [p.rising]) (sq_nonneg (c-x)))
  have tangent₀ : tangent r h η x (width h x) = 0 := p.stop
  have fixed := move_defect r h η x c (width h x)
  rw [tangent₀,mul_zero,add_zero] at fixed
  unfold value
  linarith only [fixed,move_rank r h η c g (width h x),prod,rank,hg]

theorem Peak.lower (p : Peak r h η x) (w : ℝ) :
    value r h η x + (w-width h x)^2/16 ≤ cost r h η x r w := by
  have sq := pow_le_pow_left₀ (by linarith only [p.low] : 0 ≤ x) p.range.2 2
  have z : 3/4 ≤ 1-x^2 := by linarith only [sq]
  have prod := mul_le_mul (by linarith only [p.range.2] : 1/2 ≤ 1-x) z
    (by norm_num) (by linarith only [p.range.2])
  unfold value
  linarith only [move_width r h η x w (by linarith only [z]),
    mul_le_mul_of_nonneg_right prod (sq_nonneg (w-width h x))]

theorem Peak.unique (p : Peak r h η x) (q : Peak r h η c) : c = x := by
  have a := p.upper q.range.1 q.range.2 (le_refl r)
  have b := q.upper p.range.1 p.range.2 (le_refl r)
  have d := q.lower (width h x)
  have e := p.lower (width h c)
  by_contra ne
  linarith only [a,b,d,e,sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
    sq_nonneg (width h x-width h c)]

theorem Peak.eq_iff (p : Peak r h η x) (lo : 1/3 ≤ c) (hi : c ≤ 1/2) (hg : g ≤ r) :
    cost r h η c g (width h x) = value r h η x ↔ c = x ∧ g = r := by
  constructor
  · intro eq
    have b := p.upper lo hi hg
    constructor
    · by_contra ne
      linarith only [eq,b,hg,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · linarith only [eq,b,hg,sq_nonneg (c-x)]
  · rintro ⟨rfl,rfl⟩
    rfl

def Uniform (r h η b : ℝ) : Prop :=
  ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1/12 ∧ ∀ c g, 1/3 ≤ c → c ≤ 1/2 → 0 ≤ g → g ≤ r →
    cost r h η c g w ≤ b

def Adapted (r h η b : ℝ) : Prop :=
  ∀ c g, 1/3 ≤ c → c ≤ 1/2 → 0 ≤ g → g ≤ r →
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1/12 ∧ cost r h η c g w ≤ b

/-- The set of achievable upper bounds is the same whether the width depends on c, g or is fixed globally. -/
theorem Peak.minimax (p : Peak r h η x) (b : ℝ) :
    (Uniform r h η b ↔ value r h η x ≤ b) ∧ (Adapted r h η b ↔ value r h η x ≤ b) := by
  have ua : Uniform r h η b → Adapted r h η b := by
    rintro ⟨w,a,d,test⟩ c g l u z v
    exact ⟨w,a,d,test c g l u z v⟩
  have av : Adapted r h η b → value r h η x ≤ b := by
    intro ad
    obtain ⟨w,_,_,test⟩ := ad x r p.range.1 p.range.2 (by linarith only [p.rank]) le_rfl
    linarith only [p.lower w,test,sq_nonneg (w-width h x)]
  have vu : value r h η x ≤ b → Uniform r h η b := by
    intro lim
    refine ⟨width h x,p.fit.1,p.fit.2,?_⟩
    intro c g l u _ v
    linarith only [p.upper l u v,v,lim,sq_nonneg (c-x)]
  exact ⟨⟨av ∘ ua,vu⟩,⟨av,ua ∘ vu⟩⟩

/-- Bracket the true saddle-point value from both sides using the width optimized at the rational point l. -/
theorem bracket {a b : ℝ} (hr : 1 ≤ r) (hh : 0 ≤ h) (hm : h ≤ 1/10^4) (he : 0 ≤ η)
    (hl : 473/1000 ≤ l) (hu : u ≤ 474/1000) (ord : l ≤ u)
    (left : 0 < critical r h η l) (right : critical r h η u < 0)
    (up : 0 ≤ slope r h (width h l))
    (lower : a < value r h η l) (upper : value r h η l + (u-l)*critical r h η l < b) :
    ∃ x, Peak r h η x ∧ l < x ∧ x < u ∧ a < value r h η x ∧ value r h η x < b := by
  obtain ⟨x,p,lo,hi⟩ := locate hr hh hm he hl hu ord left right
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ l) (by linarith : l ≤ 1/2) 2
  refine ⟨x,p,lo,hi,?_,?_⟩
  · have t := move_width r h η l (width h x) (by linarith only [sq])
    have cmp := p.upper (by linarith only [hl] : 1/3 ≤ l) (by linarith only [hu,ord]) (le_refl r)
    have gap := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-l) (by linarith : 0 ≤ 1-l^2))
      (sq_nonneg (width h x-width h l))
    unfold value at lower
    linarith only [t,cmp,gap,lower,sq_nonneg (l-x)]
  have gap := mul_nonneg (mul_nonneg up (sq_nonneg (x-l)))
    (by linarith only [lo,hl] : 0 ≤ x+2*l-1)
  have le := mul_le_mul_of_nonneg_right hi.le left.le
  have fix := p.lower (width h l)
  unfold value critical at upper
  unfold critical at le
  linarith only [upper,move_defect r h η l x (width h l),le,gap,fix,sq_nonneg (width h l-width h x)]

/-- Location and minimum upper bound of the leading-term saddle point; endpoint inequalities are proved by purely rational arithmetic. -/
theorem ideal :
    ∃ x, Peak 1 0 0 x ∧ 473687521678/10^12 < x ∧ x < 473687521679/10^12 ∧
      109777343295063/10^15 < value 1 0 0 x ∧ value 1 0 0 x < 109777343295064/10^15 := by
  apply bracket <;> norm_num [critical,tangent,slope,area,width,value,cost]

def cap : ℝ := 1+1/10^16

def offset : ℝ := (1-cap)/2+13/10^6

/-- Optimal value when including the same error term as in the common-neighborhood theorem. -/
theorem adjusted :
    ∃ x, Peak cap offset (1/10^7) x ∧ 473675169131/10^12 < x ∧ x < 473675169132/10^12 ∧
      109777746496697/10^15 < value cap offset (1/10^7) x ∧
      value cap offset (1/10^7) x < 109777746496698/10^15 := by
  apply bracket <;> norm_num [cap,offset,critical,tangent,slope,area,width,value,cost]

/-- Transfer the per-width cost verified over the rationals to the reals. -/
theorem contact_eq (c w : ℚ) :
    (CernyBudget.contactCost c w : ℝ) = cost cap offset (1/10^7) c cap w := by
  unfold CernyBudget.contactCost CernyBudget.rising CernyBudget.intercept
    CernyBudget.contactArea CernyBudget.topRank
  push_cast
  unfold cost area offset cap
  ring

def derivative (x : ℝ) := -2+28*x+14*x^2-100*x^3-75*x^4

theorem identities (p : Peak 1 0 0 x) :
    derivative x = 0 ∧ value 1 0 0 x = (2+14*x^2-25*x^4)/(24*(1+x)) := by
  have sq := pow_le_pow_left₀ (by linarith only [p.low] : 0 ≤ x) p.range.2 2
  have a : 0 < 1-x^2 := by linarith only [sq]
  have b : 0 < 1+x := by linarith only [p.low]
  have aux : critical 1 0 0 x * (24*(1+x)^2) = derivative x := by
    unfold critical tangent slope area width derivative
    field_simp
    ring
  rw [p.stop,zero_mul] at aux
  refine ⟨aux.symm,?_⟩
  unfold value cost area width
  field_simp
  ring

private theorem no_root {a b : ℕ} (cop : Nat.Coprime a b) (nb : 0 < b)
    (lo : (1:ℝ)/3 ≤ (a:ℝ)/b) (hi : (a:ℝ)/b ≤ 1/2) :
    derivative ((a:ℝ)/b) ≠ 0 := by
  have bp : (0:ℝ) < b := by exact_mod_cast nb
  intro root
  unfold derivative at root
  field_simp at root
  have eq : 28*a*b^3+14*a^2*b^2 = 2*b^4+(100*a^3*b+75*a^4) := by
    exact_mod_cast (show 28*(a:ℝ)*b^3+14*(a:ℝ)^2*b^2 =
      2*(b:ℝ)^4+(100*(a:ℝ)^3*b+75*(a:ℝ)^4) by linarith only [root])
  have right : a ∣ 100*a^3*b+75*a^4 := ⟨100*a^2*b+75*a^3,by ring⟩
  have dvd : a ∣ 2*b^4 := by
    apply (Nat.dvd_add_iff_left right).mpr
    rw [← eq]
    exact ⟨28*b^3+14*a*b^2,by ring⟩
  have le := Nat.le_of_dvd (by decide : 0 < 2) ((cop.pow_right 4).dvd_of_dvd_mul_right dvd)
  rw [le_div_iff₀ bp] at lo
  rw [div_le_iff₀ bp] at hi
  have lower : b ≤ 3*a := by exact_mod_cast (show (b:ℝ) ≤ 3*a by linarith only [lo])
  have upper : 2*a ≤ b := by exact_mod_cast (show 2*(a:ℝ) ≤ b by linarith only [hi])
  have bu : b ≤ 6 := by omega
  have ap : 0 < a := by omega
  interval_cases a <;> interval_cases b <;> norm_num at eq

theorem fraction {a b : ℕ} (nb : 0 < b)
    (lo : (1:ℝ)/3 ≤ (a:ℝ)/b) (hi : (a:ℝ)/b ≤ 1/2) :
    derivative ((a:ℝ)/b) ≠ 0 := by
  have pos := Nat.gcd_pos_of_pos_right a nb
  let k := a.gcd b
  have ak : a / k * k = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bk : b / k * k = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have kp : (0:ℝ) < k := by exact_mod_cast pos
  have bp : 0 < b/k := Nat.pos_of_ne_zero (by intro z; rw [z,zero_mul] at bk; omega)
  have eq : ((a/k:ℕ):ℝ) / ((b/k:ℕ):ℝ) = (a:ℝ)/b := by
    rw [← mul_div_mul_right _ _ kp.ne']
    norm_cast
    rw [ak,bk]
  rw [← eq] at lo hi ⊢
  exact no_root (Nat.coprime_div_gcd_div_gcd pos) bp lo hi

/-- Clearing denominators in the quartic leaves a nonzero integer. -/
theorem integer_gap {a b : ℕ} (nb : 0 < b)
    (lo : (1:ℝ)/3 ≤ (a:ℝ)/b) (hi : (a:ℝ)/b ≤ 1/2) :
    1 ≤ |derivative ((a:ℝ)/b)| * (b:ℝ)^4 := by
  have pos : (0:ℝ) < b := by exact_mod_cast nb
  let z : ℤ := -2*(b:ℤ)^4+28*(a:ℤ)*b^3+14*(a:ℤ)^2*b^2-100*(a:ℤ)^3*b-75*(a:ℤ)^4
  have eq : derivative ((a:ℝ)/b)*(b:ℝ)^4 = (z:ℝ) := by
    unfold derivative z
    push_cast
    field_simp
  have nz : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at eq
    exact mul_ne_zero (fraction nb lo hi) (pow_ne_zero 4 pos.ne') eq
  rw [← abs_of_pos (pow_pos pos 4),← abs_mul,eq]
  exact_mod_cast Int.one_le_abs nz

theorem variation (p : Peak 1 0 0 x) (lo : 1/3 ≤ c) (hi : c ≤ 1/2) :
    |derivative c| ≤ 100 * |c-x| := by
  let z := 28+14*(c+x)-(100+75*(c+x))*(c^2+x^2)-100*c*x
  have eq : derivative c - derivative x = z*(c-x) := by unfold derivative z; ring
  rw [(identities p).1,sub_zero] at eq
  have cp : 0 ≤ c := by linarith
  have xp : 0 ≤ x := by linarith only [p.low]
  have le : c+x ≤ 1 := by linarith only [p.high,hi]
  have u : c^2+x^2 ≤ 1/2 := by
    linarith only [pow_le_pow_left₀ cp hi 2,pow_le_pow_left₀ xp p.range.2 2]
  have ab : (100+75*(c+x))*(c^2+x^2) ≤ 175*(1/2) :=
    mul_le_mul (by linarith only [le]) u (by positivity) (by norm_num)
  have ab' : 0 ≤ (100+75*(c+x))*(c^2+x^2) := by positivity
  have cx := mul_le_mul hi p.range.2 xp (by norm_num)
  have lim : |z| ≤ 100 := by
    unfold z
    rw [abs_le]
    constructor <;> linarith only [le,cp,xp,ab,ab',cx,mul_nonneg cp xp]
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_right lim (abs_nonneg _)

/-- For an n-state automaton with c = (n−m)/n, a strict gap remains even in the
error-free relaxation. Since it tends to zero as the denominator grows, this
does not improve the asymptotic constant. -/
theorem finite_gap (p : Peak 1 0 0 x) {m n : ℕ} (hn : 0 < n)
    (defect : c = ((n-m:ℕ):ℝ)/n) (lo : 1/3 ≤ c) (hi : c ≤ 1/2) (hg : g ≤ 1) :
    cost 1 0 0 c g (width 0 x) + 1/(120000*(n:ℝ)^8) + (1-g)/125 ≤ value 1 0 0 x := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have one : 1 ≤ |derivative c| * (n:ℝ)^4 := by
    rw [defect] at lo hi ⊢
    exact integer_gap hn lo hi
  have a := one.trans (mul_le_mul_of_nonneg_right (variation p lo hi) (by positivity))
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) a 2
  rw [mul_pow,mul_pow,sq_abs] at b
  have gap : 1/(120000*(n:ℝ)^8) ≤ (c-x)^2/12 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [b]
  linarith only [gap,p.upper lo hi hg]

end CernyContactOptimum

end
