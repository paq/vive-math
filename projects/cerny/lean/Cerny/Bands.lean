module

public import Cerny.Vertical

/-!
# Area over normalized time intervals

We measure time by dividing lengths by n², shifting the origin by H, and dividing by Z.
Let μ be the mass of the core. If at time y every independent set has mass at most μ(A−By),
then we can assign to the time interval [l,b] a cost equal to μZ times the trapezoid area.
-/

@[expose] public section

namespace CernyBudget

def tail (c : ℚ) := 1-c^2
def head (c : ℚ) := c^2/2+1/10^7
def height (c t : ℚ) := (t-head c)/tail c

/-- Assume the rank of the initial word is at most r times that of the original core. -/
def start (c r : ℚ) := 1-(1-c)*r

def Area (D : ℚ → ℚ → Prop) (e c r l b T : ℚ) : Prop :=
  Layer D e (start c r) (fun t => band l b (height c t)) ((1-c)*T)

structure Model (D : ℚ → ℚ → Prop) (e c : ℚ) : Prop where
  fin : Times D
  step : 0 ≤ e
  pos : 0 ≤ c
  lt : c < 1
  cap : ∀ x t, D x t → height c t ≤ 1/2
  curve : ∀ x t, D x t → 0 < height c t → 1-x ≤ (1-c)*(1/2-height c t)

variable {D : ℚ → ℚ → Prop} {e c r l b h u T U A B : ℚ}

theorem Model.tail_pos (f : Model D e c) : 0 < tail c := by
  rw [tail,← one_pow 2, sq_sub_sq]
  exact mul_pos (by linarith only [f.pos]) (sub_pos.mpr f.lt)

theorem Area.add (p : Area D e c r l b T) (q : Area D e c r b u U)
    (lb : l ≤ b) (bu : b ≤ u) : Area D e c r l u (T+U) := by
  have t := Layer.add p q
  simp_rw [band_add lb bu] at t
  rwa [Area,mul_add]

theorem Area.le (p : Area D e c r l b T) (hc : c ≤ 1) (le : T ≤ U) :
    Area D e c r l b U := by
  obtain ⟨P,h,m,w⟩ := p
  exact ⟨P,h,m.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hc)),w⟩

theorem Model.line (f : Model D e c) (lb : l ≤ b) (slope : 0 ≤ B) (endpt : 0 ≤ A-B*b)
    (bound : ∀ x t, start c r ≤ x → D x t → ∀ y, l < y → y ≤ b → y ≤ height c t →
      1-x ≤ (1-c)*(A-B*y)) :
    Area D e c r l b ((b-l)*(A-B*((l+b)/2))) := by
  let F (z : ℚ) := (1-c)*(z*(A-B*l-B*z/2))
  have hc := sub_nonneg.mpr f.lt.le
  apply vertical (price := fun t => band l b (height c t)) f.fin f.step F (by simp [F])
    (fun _ => band_pos _ _ _) (fun _ => band_le lb _)
  · intro z _ hz
    have pos : 0 ≤ A-B*l-B*(b-l+z)/2 := by
      linarith only [endpt,mul_le_mul_of_nonneg_left hz slope]
    unfold F
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [mul_nonneg (sub_nonneg.mpr hz) pos]
  intro x t h _ due z _ hz
  let w := band l b (height c t)
  change z ≤ w at hz
  change (1-x)*(w-z) ≤ F w-F z
  by_cases h0 : w ≤ 0
  · rw [show w = z by linarith]
    simp
  have eq : w = min b (height c t)-l := max_eq_right (by
    have p := not_le.mp h0
    unfold w band at p
    exact le_of_lt ((lt_max_iff.mp p).resolve_left (lt_irrefl _)))
  have hi := bound x t h due (l+w) (by linarith)
    (by linarith only [eq,min_le_left b (height c t)])
    (by linarith only [eq,min_le_right b (height c t)])
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hz),
    mul_nonneg (mul_nonneg hc slope) (sq_nonneg (w-z))]

theorem Model.triangle (f : Model D e c) (hl : 0 ≤ l) (hb : b ≤ 1/2) (lb : l ≤ b) :
    Area D e c r l b ((b-l)*(1/2-(l+b)/2)) := by
  simpa only [one_mul] using f.line (r := r) (A := 1/2) (B := 1) lb zero_le_one
    (by linarith) (fun x t _ h y hy _ le => (f.curve x t h ((hl.trans_lt hy).trans_le le)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr f.lt.le)))

theorem Model.flat (f : Model D e c) (lb : l ≤ b) (hr : 0 ≤ r) :
    Area D e c r l b ((b-l)*r) := by
  simpa only [zero_mul,sub_zero] using f.line (r := r) (A := r) (B := 0) lb le_rfl
    (by linarith) (fun x _ h _ _ _ _ _ => by unfold start at h; linarith only [h])

def total (c r T : ℚ) := (1-c)*(r*head c + tail c*T)

theorem Model.integrate (f : Model D e c) (hr : 0 ≤ r)
    (p : Area D e c r 0 (1/2) T) :
    Bill D e (start c r) 1 (total c r T) := by
  have hc := sub_nonneg.mpr f.lt.le
  have init : Layer D e (start c r) (fun _ => head c) ((1-c)*r*head c) := by
    let F (z : ℚ) := (1-c)*r*z
    apply vertical (b := head c) f.fin f.step F (by simp [F]) (fun _ => by unfold head; positivity)
      (fun _ => le_rfl) (fun _ _ le => mul_le_mul_of_nonneg_left le (mul_nonneg hc hr))
    intro x t h _ _ z _ le
    unfold start at h
    unfold F
    linarith only [mul_le_mul_of_nonneg_right (show 1-x ≤ (1-c)*r by linarith) (sub_nonneg.mpr le)]
  rw [total,show (1-c)*(r*head c + tail c*T) = (1-c)*r*head c + tail c*((1-c)*T) by ring]
  refine (init.add (Layer.mul p f.tail_pos.le)).bill f.step
    (sub_le_self _ (mul_nonneg hc hr)) ?_
  intro x t _ _ need
  have l : height c t ≤ band 0 (1/2) (height c t) := by
    rw [band,min_eq_right (f.cap _ _ need),sub_zero]
    exact le_max_right _ _
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ f.tail_pos).mp l |>.trans_eq (mul_comm _ _))

theorem Model.raw (f : Model D e c) : Bill D e (start c 1) 1 (total c 1 (1/8)) :=
  f.integrate zero_le_one ((f.triangle le_rfl le_rfl (by norm_num)).le f.lt.le (by norm_num))

/-- Difference of cubics; the unique root of its derivative is c = 1/3. -/
theorem raw_anti (lc : l ≤ c) :
    total c 1 (1/8) ≤ total l 1 (1/8) := by
  unfold total head tail
  linarith only [mul_nonneg (sub_nonneg.mpr lc) (sq_nonneg (3*(c+l)-2)),
    mul_nonneg (sub_nonneg.mpr lc) (sq_nonneg (c-l)),lc]

end CernyBudget
