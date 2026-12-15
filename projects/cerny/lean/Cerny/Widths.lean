module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Picking one coordinate each from vectors in a common subspace

For each coordinate, choose a vector of squared norm at most A.
Consider the matrix whose columns form an orthonormal basis.
By the Cauchy-Schwarz inequality, the square of each chosen coordinate is at most A times
the squared norm of the corresponding row, and the sum of squared row norms equals the subspace dimension.
-/

@[expose] public section

namespace CernyWidths

open Finset

/-- The sum of squares of the chosen coordinates is at most A times the subspace dimension. -/
theorem estimate_subspace {I U : Type*} [Fintype I] (S : Submodule ℝ (EuclideanSpace ℝ I))
    (w : U → S) (pick : I → U) {A : ℝ} (h : ∀ u, ‖w u‖^2 ≤ A) :
    ∑ i, ((w (pick i)).val i)^2 ≤ (Module.finrank ℝ S : ℝ) * A := by
  let b := stdOrthonormalBasis ℝ S
  have row (x : S) (i : I) :
      (x.val i)^2 ≤ ‖x‖^2 * ∑ j, ((b j).val i)^2 := by
    let p : S →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp S.subtype
    have he : p x = ∑ j, b.repr x j * p (b j) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg p (b.sum_repr x)).symm
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => b.repr x j) (fun j => p (b j))
    rw [← he, ← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map] at hc
    exact hc
  have col (j) : ∑ i, ((b j).val i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    change ‖b j‖^2 = 1
    rw [b.norm_eq_one, one_pow]
  calc
    _ ≤ ∑ i, A * ∑ j, ((b j).val i)^2 :=
      sum_le_sum fun i _ => (row (w (pick i)) i).trans
        (mul_le_mul_of_nonneg_right (h _) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp [col, mul_comm]

/-- Choose a vector v (pick i) for each row i of the matrix R.
If R (v u) has squared norm at most A for all u, then the sum of squares of the chosen
coordinates is at most A times |Q|, the number of columns of R. -/
theorem estimate {I Q U : Type*} [Fintype I] [Fintype Q]
    (R : I → Q → ℝ) (v : U → Q → ℝ) (pick : I → U) {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ u, ∑ i, (∑ q, R i q * v u q)^2 ≤ A) :
    ∑ i, (∑ q, R i q * v (pick i) q)^2 ≤ (Fintype.card Q : ℝ) * A := by
  let col (q : Q) : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i => R i q)
  let S := Submodule.span ℝ (Set.range col)
  let w (u : U) : S := ⟨∑ q, v u q • col q,
    Submodule.sum_mem S fun q _ => S.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)⟩
  have he (u : U) (i : I) : (w u).val i = ∑ q, R i q * v u q := by
    change EuclideanSpace.projₗ (𝕜 := ℝ) i (∑ q, v u q • col q) = _
    rw [map_sum]
    apply sum_congr rfl
    intro q _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hw (u : U) : ‖w u‖^2 ≤ A := by
    change ‖(w u).val‖^2 ≤ A
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [he]
    exact h u
  have dim : Module.finrank ℝ S ≤ Fintype.card Q := finrank_range_le_card col
  simp_rw [← he]
  exact (estimate_subspace S w pick hw).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast dim) ha)

end CernyWidths
