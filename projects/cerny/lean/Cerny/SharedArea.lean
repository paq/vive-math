module

public import Cerny.Iteration

/-!
# Bounding Both Halves via the Same Preimage Count

Let R be the fraction of the image reached by time t. If the fraction B of outputs with
preimage size at least 2 is large, independent sets become small near time 1/4.
If B is small, then R+B used in the first half is small. Using a shared upper bound k,
take a weighted average of the areas obtained from both bounds.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c b h r z k t d u p l : ℚ} {R : ℕ → ℚ} {j : ℕ}

def frontLine (u y : ℚ) := 1/3+(3*u-2)*(1/6-y)+1/10^8

def sharedArea (b t r u : ℚ) :=
  1/9 + t*(r-1/3) + (3*u-2)*(b-t)*(1/6-(b+t)/2) + 3/10^8

theorem Inputs.front (a : Inputs D c d p R l k) (f : Model D e c) (hd : 0 ≤ d)
    (start : j*d ≤ t) (first : t ≤ b) (last : b ≤ 1/6) (hi : b ≤ l)
    (non : 0 ≤ u) (cap : R j+k+t ≤ u) :
    Area D e c r t b ((b-t)*frontLine u ((t+b)/2)) := by
  have low := (mul_nonneg (Nat.cast_nonneg _) hd).trans start
  have each (x T : ℚ) (due : D x T) (y : ℚ) (lo : t ≤ y) (up : y ≤ b)
      (late : y ≤ height c T) : 1-x ≤ (1-c)*frontLine u y := by
    apply (a.occupancy j (start.trans (first.trans hi)) x T due y (start.trans lo)
      (up.trans last) late).trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr f.lt.le)
    unfold frontLine
    linarith only [mul_le_mul_of_nonneg_right ((add_le_add_right start (R j+k)).trans cap)
      (sub_nonneg.mpr (up.trans last))]
  have positive (y : ℚ) (lo : 0 ≤ y) (up : y ≤ 1/6) : 0 ≤ frontLine u y := by
    unfold frontLine
    linarith only [lo,mul_nonneg non (sub_nonneg.mpr up)]
  rcases le_total 0 (3*u-2) with rise|fall
  · have cost := f.line (r := r) (A := 1/3+(3*u-2)/6+1/10^8) first rise
      (by unfold frontLine at positive; linarith only [positive b (low.trans first) last])
      (fun x T _ due y lo up late => by
        apply (each x T due y lo.le up late).trans_eq
        unfold frontLine
        ring)
    apply cost.le f.lt.le
    unfold frontLine
    exact le_of_eq (by ring)
  have cost := f.line (r := r) (A := frontLine u t) (B := 0) first le_rfl
    (by simpa using positive t low (first.trans last)) (fun x T _ due y start _ late => by
      simpa using each x T due t le_rfl first (start.le.trans late))
  apply cost.le f.lt.le
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr first)
  unfold frontLine
  linarith only [mul_nonpos_of_nonpos_of_nonneg fall (sub_nonneg.mpr first)]

theorem Rule.shared (f : Rule D e c R) (none : ¬Witness D c b)
    (non : 0 ≤ r) (lo : 0 ≤ t) (tb : t ≤ b) (up : b ≤ 1/4-z) (pos : 0 ≤ z)
    (sav : Saving D c (1/4-z) k) (small : k ≤ 1/2)
    (part : Area D e c r t b ((b-t)*frontLine u ((t+b)/2))) :
    Area D e c r 0 (1/2) (sharedArea b t r u - gain z k) := by
  have a := (f.toModel.flat lo non).add part lo tb
  have mid := f.toModel.line (r := r) (A := 1/3+1/10^8) (B := 0) up le_rfl (by norm_num)
    (fun _ _ _ need _ lt _ hi => by rw [zero_mul,sub_zero]; exact f.gap none need (lt.le.trans hi))
  have b' := a.add mid (lo.trans tb) up
  have c₀ := b'.add (f.toModel.arc sav small (by linarith)) (by linarith) (by linarith)
  have tail₀ := f.toModel.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/4) le_rfl (by norm_num)
  refine (c₀.add tail₀ (by norm_num) (by norm_num)).le f.lt.le ?_
  unfold primitive gain sharedArea frontLine
  linarith only [lo,tb]

variable {g θ δ P w s k' : ℚ} {i m : ℕ}

/-- Combine the two first-half bounds, then subtract the second-half area using the same k. -/
def combined (b h z δ P w s θ : ℚ) (i m : ℕ) (g k : ℚ) :=
  let t := (i+m:ℚ)*δ
  let u := advance i m δ P w s k + k + t
  (1-θ)*bendArea b h g δ + θ*sharedArea b t g u - gain z k

def Balanced (b z δ P θ : ℚ) (i m : ℕ) : Prop :=
  let t := (i+m:ℚ)*δ
  0 ≤ θ ∧ θ ≤ 1 ∧ (θ = 0 ∨ t ≤ b) ∧
    θ*3*(2-P)*(b-t)*(1/6-(b+t)/2) ≤ 2*z^2
  deriving Decidable

theorem Balanced.mono (bal : Balanced b z δ P θ i m) (le : k ≤ k') :
    combined b h z δ P w s θ i m g k' ≤ combined b h z δ P w s θ i m g k := by
  have sign := bal.2.2.2
  unfold combined sharedArea gain advance
  linarith only [mul_le_mul_of_nonneg_right sign (sub_nonneg.mpr le)]

theorem Inputs.combined_area (a : Inputs D c (delay c) p R (1/4-z) k)
    (f : Rule D e c R) (shape : Curved D c) (none : ¬Witness D c b)
    (non : 0 ≤ g) (le : delay c ≤ δ) (lo : 0 ≤ h) (hb : h ≤ b)
    (up : b ≤ 1/4-z) (pos : 0 ≤ z) (last : b ≤ 1/6)
    (rank : R (i+m) ≤ advance i m δ P w s k) (bal : Balanced b z δ P θ i m) :
    Area D e c g 0 (1/2) (combined b h z δ P w s θ i m g k) := by
  have first := f.saved shape le none non lo hb up pos last a.saving a.upper
  obtain ⟨tp,stop,zero|paid,_⟩ := bal
  · simpa [combined,zero] using first
  let t := (i+m:ℚ)*δ
  let u := advance i m δ P w s k + k + t
  have dp := f.toModel.delay_pos.le
  have ep : 0 ≤ t := mul_nonneg (by positivity) (dp.trans le)
  have start : (↑(i+m):ℚ)*delay c ≤ t := by
    unfold t
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_left le (by positivity)
  have cost : R (i+m) + k + t ≤ u := by unfold u; linarith only [rank]
  have un := (add_nonneg (add_nonneg (f.nonnegative (i+m)) a.nonneg) ep).trans cost
  have part := a.front (r := g) f.toModel dp start paid last up un cost
  have second := f.shared none non ep paid up pos a.saving a.upper part
  rcases le_total (bendArea b h g δ) (sharedArea b t g u) with smaller|smaller
  · apply first.le f.lt.le
    change bendArea b h g δ - gain z k ≤
      (1-θ)*bendArea b h g δ + θ*sharedArea b t g u - gain z k
    linarith only [mul_le_mul_of_nonneg_left smaller tp]
  apply second.le f.lt.le
  change sharedArea b t g u - gain z k ≤
    (1-θ)*bendArea b h g δ + θ*sharedArea b t g u - gain z k
  linarith only [mul_le_mul_of_nonneg_left smaller (sub_nonneg.mpr stop)]

end CernyBudget
