module

public import Mathlib.Topology.Sion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A common probability distribution for all directions in a box

The minimizing player chooses a probability distribution and the maximizing player
chooses a point in the box. We compare the payoff at a saddle point with the payoff
obtained by concentrating all mass on a single index chosen for that point.
-/

public section

namespace CernySaddle

private theorem convexBox {J : Type*} (a b : J → ℝ) : Convex ℝ (Set.Icc a b) := by
  rw [← Set.pi_univ_Icc]
  exact convex_pi fun _ _ => convex_Icc _ _

/-- If every direction admits an index with nonpositive inner product, then a single
probability distribution makes the average inner product nonpositive in all directions. -/
theorem mix {I Q : Type*} [Fintype I] [Nonempty I] [Fintype Q]
    (g : I → Q → ℝ) (x : Q → ℝ) {B : ℝ} (hB : 0 < B)
    (h : ∀ y : Q → ℝ, (∀ q, 0 ≤ y q) → (∀ q, y q ≤ B) →
      ∃ i, ∑ q, (y q - x q) * g i q ≤ 0) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ y : Q → ℝ, (∀ q, 0 ≤ y q) → (∀ q, y q ≤ B) →
        ∑ i, p i * (∑ q, (y q - x q) * g i q) ≤ 0 := by
  classical
  let P := Set.Icc (0 : I → ℝ) 1 ∩ {p | ∑ i, p i = 1}
  let Y := Set.Icc (0 : Q → ℝ) (fun _ => B)
  let d (i : I) := fun j : I => if j = i then (1 : ℝ) else 0
  have hd (i : I) : d i ∈ P := by
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
    · by_cases he : j = i <;> simp [d, he]
    · by_cases he : j = i <;> simp [d, he]
    · simp [d]
  have cP : Convex ℝ P := by
    refine (convexBox _ _).inter ?_
    intro p hp r hr a b _ _ hab
    change ∑ i, p i = 1 at hp
    change ∑ i, r i = 1 at hr
    change ∑ i, (a • p + b • r) i = 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp, hr, mul_one, hab]
  have kP : IsCompact P :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have cY : Convex ℝ Y := convexBox _ _
  have nY : Y.Nonempty := ⟨0, le_rfl, fun _ => hB.le⟩
  let f (p : I → ℝ) (y : Q → ℝ) := ∑ i, p i * (∑ q, (y q - x q) * g i q)
  have cv (y : Q → ℝ) : ConvexOn ℝ P (fun p => f p y) := by
    refine ⟨cP, ?_⟩
    intro p _ r _ a b _ _ _
    apply le_of_eq
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have cc (p : I → ℝ) : ConcaveOn ℝ Y (f p) := by
    refine ⟨cY, ?_⟩
    intro y _ z _ a b _ _ hab
    have shift (q : Q) :
        a * (y q - x q) + b * (z q - x q) = a * y q + b * z q - x q := by
      rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hab, one_mul]
    apply le_of_eq
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← shift,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  obtain ⟨p, hp, z, hz, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    ⟨_, hd (Classical.arbitrary I)⟩ cP kP
    (fun y _ => ContinuousOn.lowerSemicontinuousOn (by unfold f; fun_prop))
    (fun y _ => (cv y).quasiconvexOn) cY nY isCompact_Icc
    (fun p _ => ContinuousOn.upperSemicontinuousOn (by unfold f; fun_prop))
    (fun p _ => (cc p).quasiconcaveOn)
  obtain ⟨i, hi⟩ := h z hz.1 hz.2
  refine ⟨p, hp.1.1, hp.2, fun y hy hy' => (hs (d i) (hd i) y ⟨hy, hy'⟩).trans ?_⟩
  simpa [f, d] using hi

end CernySaddle
