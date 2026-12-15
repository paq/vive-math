module

public import Cerny.PairWeights
public import Cerny.PairLadder

/-!
# Weight Sum Across Expanding Layers

Suppose weight F is at least a on the initial set and drops by at most σ per step.
If the vertex fraction up to layer j is at least (2j+1)p, summing width-σ slices
yields an overall average lower bound of p((2k+1)a − k(k+1)σ).
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyOscillation
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G E H : V → Finset V} {r δ γ a t R p z : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}


variable {σ : ℚ}

theorem Flow.layer_sum (f : Flow M R) (F : V → ℚ)
    (pos : ∀ x, 0 ≤ F x) (non : 0 ≤ σ)
    (k : ℕ) (room : (k:ℚ)*σ ≤ a)
    (layers : ∀ i : ℕ, i ≤ k → (2*(i:ℚ)+1)*p*10^12 ≤
      mass R (univ.filter fun y => -F y ≤ -a+(i:ℚ)*σ)) :
    p*((2*(k:ℚ)+1)*a-(k:ℚ)*(k+1:ℚ)*σ) ≤ avg F := by
  let A (i : ℕ) := univ.filter fun y => -F y ≤ -a+(i:ℚ)*σ
  let B (i : ℕ) (y : V) := max 0 (F y-a+(i:ℚ)*σ)
  have bound (i : ℕ) (le : i ≤ k) : (i:ℚ)^2*p*σ*10^12 ≤ R * ∑ y, B i y := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul]
      exact mul_nonneg f.pos.le (sum_nonneg fun _ _ => le_max_left _ _)
    | succ i ih =>
      have one (y : V) (_ : y ∈ univ) : B i y + (if y ∈ A i then σ else 0) ≤ B (i+1) y := by
        unfold B
        rw [Nat.cast_succ]
        split
        next h =>
          rw [max_eq_right (by linarith only [(mem_filter.mp h).2] : 0 ≤ F y-a+(i:ℚ)*σ)]
          exact le_trans (by linarith : _ ≤ F y-a+((i:ℚ)+1)*σ) (le_max_right _ _)
        next => rw [add_zero]; exact max_le_max le_rfl (by linarith only [non])
      have inc := mul_le_mul_of_nonneg_left (sum_le_sum one) f.pos.le
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul,mul_add,← mul_assoc R (↑(A i).card)] at inc
      have step := mul_le_mul_of_nonneg_right (layers i (by omega)) non
      change _ ≤ (R*((A i).card:ℚ))*σ at step
      rw [Nat.cast_succ]
      linarith only [inc,step,ih (by omega)]
  have last (y : V) (_ : y ∈ univ) :
      B k y + (if y ∈ A k then a-(k:ℚ)*σ else 0) ≤ F y := by
    unfold B
    split
    next h =>
      rw [max_eq_right (by linarith only [(mem_filter.mp h).2] : 0 ≤ F y-a+(k:ℚ)*σ)]
      linarith
    next h =>
      have fail : ¬ -F y ≤ -a+(k:ℚ)*σ := fun le => h (mem_filter.mpr ⟨mem_univ y,le⟩)
      rw [max_eq_left (by linarith only [not_le.mp fail] : F y-a+(k:ℚ)*σ ≤ 0),add_zero]
      exact pos y
  have tot := mul_le_mul_of_nonneg_left (sum_le_sum last) f.pos.le
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,mul_add,← mul_assoc R (↑(A k).card),f.scale F] at tot
  have lastStep := mul_le_mul_of_nonneg_right (layers k le_rfl) (sub_nonneg.mpr room)
  change _ ≤ (R*((A k).card:ℚ))*(a-(k:ℚ)*σ) at lastStep
  linarith only [bound k le_rfl,tot,lastStep]

end CernyPairCover
