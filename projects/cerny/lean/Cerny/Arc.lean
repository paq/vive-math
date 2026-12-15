module

public import Cerny.Bend

/-!
# Integrating a quadratic

Move leftward by z from time 1/4 and express the area under the quadratic
by the cubic polynomial primitive. The needed integral bounds follow from
differences over the rationals.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

/-- Area measured with the right endpoint 1/4 as the origin. -/
def primitive (k z : ℚ) := (1/4+1/10^8)*z + (1-2*k)*z^2 + 4*z^3/3

theorem primitive_bound (upper : k ≤ 1/2) (non : 0 ≤ y) (le : y ≤ z) :
    (z-y)*parabola k (1/4-y) ≤ primitive k z - primitive k y := by
  have p : 0 ≤ 1-2*k+4*y := by linarith
  unfold parabola primitive
  linarith only [mul_nonneg p (sq_nonneg (z-y)),pow_nonneg (sub_nonneg.mpr le) 3]

theorem Model.right_area (f : Model D e c) (s P : ℚ → ℚ)
    (sav : ∀ x t, D x t → ∀ y, l < y → y ≤ u → y ≤ height c t → 1-x ≤ (1-c)*s y)
    (hl : l ≤ u) (non : ∀ z, 0 ≤ z → 0 ≤ P z)
    (slope : ∀ y z, 0 ≤ y → y ≤ z → (z-y)*s (u-y) ≤ P z-P y) :
    Area D e c r l u (P (u-l)) := by
  let b : ℚ := u-l
  let F (v : ℚ) := (1-c)*(P b - P (b-v))
  have hc := sub_nonneg.mpr f.lt.le
  apply vertical (price := fun t => band l u (height c t)) f.fin f.step F (by simp [F])
    (fun _ => band_pos _ _ _) (fun _ => band_le hl _)
  · intro v _ hv
    have p : 0 ≤ b-v := sub_nonneg.mpr hv
    unfold F
    apply mul_le_mul_of_nonneg_left _ hc
    exact sub_le_self _ (non _ p)
  intro x t _ _ due v _ hv
  let w := band l u (height c t)
  change v ≤ w at hv
  change (1-x)*(w-v) ≤ F w-F v
  by_cases h0 : w ≤ 0
  · rw [show w = v by linarith]
    simp
  have eq : w = min u (height c t)-l := max_eq_right (by
    have p := not_le.mp h0
    unfold w band at p
    exact le_of_lt ((lt_max_iff.mp p).resolve_left (lt_irrefl _)))
  have up : w ≤ b := band_le hl _
  have hi := sav x t due (u-(b-w)) (by unfold b; linarith) (by linarith only [up])
    (by unfold b; linarith only [eq,min_le_right u (height c t)])
  have trig := slope _ _ (sub_nonneg.mpr up) (sub_le_sub_left hv b)
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left trig hc]

def integral (A B F l u : ℚ) :=
  A*(u-l)+B*(u-l)^2/2+F*(u-l)^3/3

theorem Model.quadratic (f : Model D e c) {A B F : ℚ} (lo : l ≤ u)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (fp : 0 ≤ F)
    (h : ∀ x t, D x t → ∀ y, l < y → y ≤ u → y ≤ height c t →
      1-x ≤ (1-c)*(A+B*(u-y)+F*(u-y)^2)) :
    Area D e c r l u (integral A B F l u) := by
  apply f.right_area (fun y => A+B*(u-y)+F*(u-y)^2)
    (fun z => A*z+B*z^2/2+F*z^3/3) h lo (by intro z hz; positivity)
  intro y z hy le
  linarith only [mul_nonneg bp (sq_nonneg (z-y)),
    mul_nonneg (mul_nonneg fp hy) (sq_nonneg (z-y)),
    mul_nonneg fp (pow_nonneg (sub_nonneg.mpr le) 3)]

theorem Model.arc (f : Model D e c) (sav : Saving D c l k) (upper : k ≤ 1/2)
    (hl : l ≤ 1/4) :
    Area D e c r l (1/4) (primitive k (1/4-l)) := by
  apply f.right_area (parabola k) (primitive k) (fun x t d y py => sav x t d y py.le) hl _
    (fun _ _ => primitive_bound upper)
  intro t ht
  have pos : 0 ≤ 1-2*k := by linarith
  unfold primitive
  positivity

/-- Guaranteed area reduction regardless of how many outputs have preimage size at least 4. -/
def rebate (k : ℚ) := min (233/10^5+7*k/8000) (256/10^5)-k/72

theorem Model.narrow_area (f : Model D e c) (sav : Narrow D c k)
    (pos : 0 ≤ k) :
    Area D e c r (1/6) (1/2) (1/18-rebate k+1/10^8) := by
  rcases sav with left | ⟨z,a,ap,t,zp,top,first,second⟩
  · have arc := f.arc (r := r) left (by linarith) (by norm_num)
    have endpt := f.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/4) le_rfl (by norm_num)
    refine (arc.add endpt (by norm_num) (by norm_num)).le f.lt.le ?_
    unfold rebate primitive
    linarith only [pos,min_le_right (233/10^5+7*k/8000) (256/10^5:ℚ)]
  have u : z+2*a-k ≤ 1/2 := by linarith
  let T : ℚ := 229/1000
  have lo : 1/6 ≤ T := by norm_num [T]
  let G := min (57/200:ℚ) ((1-z)/2)
  have g₀ : 1/4 ≤ G := le_min (by norm_num) (by linarith only [top])
  have g₁ : G ≤ 57/200 := min_le_left _ _
  have g₂ : G ≤ (1-z)/2 := min_le_right _ _
  have hi : T ≤ G := by unfold T; linarith only [g₀]
  have p := f.quadratic (r := r) lo
    (A := parabola (z+2*a-k) T) (B := 2*(1-2*(z+2*a-k))+8*(1/4-T)) (F := 4)
    (by
      unfold parabola T
      linarith only [u])
    (by unfold T; linarith only [u]) (by norm_num) (by
      intro x t due y yl high late
      refine (first x t due y yl.le (high.trans (by norm_num [T])) late).trans_eq ?_
      unfold parabola
      ring)
  have q := f.quadratic (r := r) hi
    (A := tripleArc z a G) (B := 5-12*G-3*z+6*a) (F := 6)
    (by
      unfold tripleArc
      linarith only [mul_nonneg (show 0 ≤ 1-3*(1/2-G) by linarith only [g₀]) zp,
        mul_nonneg (show 0 ≤ 3*(1/2-G)-1/2 by linarith only [g₁])
          (show 0 ≤ 1-2*(G-a) by linarith only [g₁,ap])])
    (by linarith only [top,ap,g₁]) (by norm_num) (by
      intro x t due y yl high late
      refine (second x t due y (lo.trans yl.le) (high.trans g₁)
        (by linarith only [g₂,high]) late).trans_eq ?_
      unfold tripleArc
      ring)
  have endpt := f.triangle (r := r) (by linarith only [g₀] : 0 ≤ G) le_rfl
    (by linarith only [g₁])
  refine ((p.add q lo hi).add endpt (by linarith only [g₀]) (by linarith only [g₁])).le f.lt.le ?_
  unfold integral parabola tripleArc rebate T
  have save := min_le_left (233/10^5+7*k/8000) (256/10^5:ℚ)
  rcases le_total z (43/100:ℚ) with left|right
  · rw [show G = 57/200 by unfold G; exact min_eq_left (by linarith only [left])]
    linarith only [save,pos,ap,left]
  rw [show G = (1-z)/2 by unfold G; exact min_eq_right (by linarith only [right])]
  have dev := sq_nonneg (z-43/100)
  linarith only [save,pos,ap,mul_nonneg ap dev,mul_nonneg ap (sub_nonneg.mpr right),
    mul_le_mul_of_nonneg_right top (sq_nonneg (z-443/1000)),sq_nonneg (z-44/100),
    sq_nonneg (z-442/1000),sq_nonneg (z-443/1000),sq_nonneg (z-444/1000)]

/-- Area when an independent set can exceed 1/3 only up to time u. -/
def earlyArea (u h r : ℚ) := 1/9 + middle u - h*(1/2-r-h/2) + 2/10^8

/-- Area reduction from bounding only the final stretch of length z by a quadratic. -/
def gain (z k : ℚ) := z/12 - 1/288 - (1-2*k)*z^2 - 4*z^3/3

theorem Model.front (f : Model D e c) (non : 0 ≤ r)
    (lo : 0 ≤ h) (hu : h ≤ u) (up : u ≤ 1/2) :
    Area D e c r 0 u (h*r+(u-h)*(1/2-(h+u)/2)) := by
  simpa only [sub_zero] using
    (f.flat lo non).add (f.triangle lo up hu) lo hu

theorem Rule.plain (f : Rule D e c R) (none : ¬Witness D c u) (non : 0 ≤ r)
    (lo : 0 ≤ h) (hu : h ≤ u) (up : u ≤ 1/6) :
    Area D e c r 0 (1/2) (earlyArea u h r) := by
  have a := f.toModel.front non lo hu (by linarith : u ≤ 1/2)
  have bound := a.add (f.ceiling none (lo.trans hu) up) (lo.trans hu) (by linarith)
  exact bound.le f.lt.le (by unfold earlyArea middle; linarith)

/-- Incorporate the rank drop obtained from the same set into the earlier area. -/
def bendArea (u h r δ : ℚ) :=
  earlyArea u h r + 1/10^8 - ((u-δ)^2*(1/2-2*u-δ) - (h-δ)^2*(1/2-2*h-δ))

theorem Model.bent_front {δ : ℚ} (f : Model D e c) (shape : Curved D c)
    (le : delay c ≤ δ) (non : 0 ≤ r) (lo : 0 ≤ h) (hu : h ≤ u) (up : u ≤ 1/6) :
    Area D e c r 0 u
      (h*r+integral (bend δ u) (12*(1/6-u)+6*δ) 6 h u) := by
  have d := f.delay_pos.le.trans le
  have l : 0 ≤ 1/6-u := sub_nonneg.mpr up
  have b := f.quadratic (r := r) hu
    (A := bend δ u) (B := 12*(1/6-u)+6*δ) (F := 6)
    (by unfold bend; positivity) (by positivity) (by norm_num) (by
      intro x t due y yl high late
      refine (shape x t due δ le y (lo.trans_lt yl) (high.trans up) late).trans_eq ?_
      unfold bend
      ring)
  simpa only [sub_zero] using (f.flat lo non).add b lo hu

theorem Rule.bent {δ : ℚ} (f : Rule D e c R) (shape : Curved D c) (le : delay c ≤ δ)
    (none : ¬Witness D c u) (non : 0 ≤ r) (lo : 0 ≤ h) (hu : h ≤ u) (up : u ≤ 1/6) :
    Area D e c r 0 (1/2) (bendArea u h r δ) := by
  have a := f.toModel.bent_front shape le non lo hu up
  have bound := a.add (f.ceiling none (lo.trans hu) up) (lo.trans hu) (by linarith)
  exact bound.le f.lt.le (by unfold bendArea earlyArea middle integral bend; linarith only [lo,up])

theorem Rule.saved {δ : ℚ} (f : Rule D e c R) (shape : Curved D c) (le : delay c ≤ δ)
    (none : ¬Witness D c u) (non : 0 ≤ r) (lo : 0 ≤ h) (hu : h ≤ u)
    (up : u ≤ 1/4-z) (pos : 0 ≤ z) (last : u ≤ 1/6)
    (sav : Saving D c (1/4-z) k) (small : k ≤ 1/2) :
    Area D e c r 0 (1/2) (bendArea u h r δ - gain z k) := by
  have a := f.toModel.bent_front shape le non lo hu last
  have mid := f.toModel.line (r := r) (A := 1/3+1/10^8) (B := 0) up le_rfl (by norm_num)
    (fun _ _ _ need _ lt _ hi => by rw [zero_mul,sub_zero]; exact f.gap none need (lt.le.trans hi))
  have b := a.add mid (lo.trans hu) up
  have c₀ := b.add (f.toModel.arc sav small (by linarith)) (by linarith) (by linarith)
  have tail₀ := f.toModel.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/4) le_rfl (by norm_num)
  refine (c₀.add tail₀ (by norm_num) (by norm_num)).le f.lt.le ?_
  unfold primitive gain bendArea earlyArea middle bend integral
  linarith only [lo,hu,last]

/-- Starting from that rank, a sufficient area bound holds. -/
def Covers (D : ℚ → ℚ → Prop) (e c g T : ℚ) : Prop :=
  ∃ r A, g ≤ r ∧ 0 ≤ r ∧ Area D e c r 0 (1/2) A ∧ total c r A ≤ T

theorem Covers.weaken {g' T' : ℚ} (m : Covers D e c g T)
    (le : g' ≤ g) (cost : T ≤ T') : Covers D e c g' T' := by
  obtain ⟨r,A,up,pos,bound,price⟩ := m
  exact ⟨r,A,le.trans up,pos,bound,price.trans cost⟩

theorem Rule.no_late (f : Rule D e c R) : ¬ Witness D c (1/6) := by
  rintro ⟨x,t,due,high,large⟩
  exact (f.range due large).not_ge high

theorem raw_identity (c : ℚ) :
    total c 1 (1/8) = 1/9+(1-3*c)^3/72+(1-c)/10^7 := by
  unfold total head tail
  ring

end CernyBudget
