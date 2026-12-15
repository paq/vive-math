module

public import Cerny.Compression
public import Cerny.Resolution

/-!
# Summing per-rank costs across intervals

Regardless of how much the rank drops in a single step, the cost can be paid
using only the first interval of width 1/n. When crossing a boundary, we spend
the 1/n reserved at that boundary. This avoids comparing slopes at contact
points between different upper bounds.
-/

@[expose] public section

namespace CernyBudget

open Finset CernyRanks CernyGreedy CernyCompression CernyIntervals
open CernyReturn CernyThreshold

/-- D x t means that a set of defect ratio x incurs cost t. -/
def Bill (D : ℚ → ℚ → Prop) (e a b T : ℚ) : Prop :=
  a ≤ b ∧ ∃ P : ℚ → ℚ, Monotone P ∧ P 1 - P 0 ≤ T ∧
    ∀ x t, a ≤ x → x+e ≤ b → D x t → e*t ≤ P (x+e) - P x

variable {D : ℚ → ℚ → Prop} {a b c u v w e T U : ℚ}

theorem Bill.le (h : Bill D e a b T) (le : T ≤ U) : Bill D e a b U := by
  obtain ⟨ab,P,m,t,bound⟩ := h
  exact ⟨ab,P,m,t.trans le,bound⟩

theorem Bill.join (p : Bill D e a b T) (q : Bill D e b c U) (he : 0 ≤ e)
    (limit : ∀ x t, D x t → t ≤ 1) :
    Bill D e a c (T+U+e) := by
  obtain ⟨ab,P,m,s,hp⟩ := p
  obtain ⟨bc,Q,n,t,hq⟩ := q
  let H (x : ℚ) := if b ≤ x then e else 0
  have hm : Monotone H := by
    intro x y xy
    unfold H
    split_ifs <;> linarith
  refine ⟨ab.trans bc,fun x => P x + Q x + H x,(m.add n).add hm,?_,?_⟩
  · dsimp only [H]
    split_ifs <;> linarith only [s,t,he]
  intro x z hx hy hz
  dsimp only
  have px := m (show x ≤ x+e by linarith)
  have qx := n (show x ≤ x+e by linarith)
  have h := hm (show x ≤ x+e by linarith)
  rcases le_total (x+e) b with le|le
  · linarith only [hp x z hx le hz,qx,h]
  rcases le_or_gt b x with ge|ge
  · linarith only [hq x z ge hy hz,px,h]
  unfold H
  rw [ite_eq_left le,ite_eq_right ge.not_ge]
  linarith only [mul_le_mul_of_nonneg_left (limit x z hz) he,px,qx]

theorem support (ab : a ≤ b) (he : 0 ≤ e) (P : ℚ → ℚ)
    (mono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → P x ≤ P y)
    (cost : ∀ x y t, a ≤ x → x ≤ y → y ≤ b → D x t → (y-x)*t ≤ P y-P x) :
    Bill D e a b (P b - P a) := by
  let C (x : ℚ) := max a (min b x)
  have c₁ (x) : a ≤ C x := le_max_left _ _
  have c₂ (x) : C x ≤ b := max_le ab (min_le_left _ _)
  have exactC (x) (lo : a ≤ x) (hi : x ≤ b) : C x = x := by
    unfold C
    rw [min_eq_right hi,max_eq_right lo]
  refine ⟨ab,P ∘ C,?_,?_,?_⟩
  · intro x y xy
    exact mono _ _ (c₁ x) (max_le_max le_rfl (min_le_min le_rfl xy)) (c₂ y)
  · exact sub_le_sub (mono _ _ (c₁ 1) (c₂ 1) le_rfl) (mono _ _ le_rfl (c₁ 0) (c₂ 0))
  intro x t hx hy due
  simp only [Function.comp_apply,exactC _ hx (by linarith : x ≤ b),
    exactC _ (by linarith : a ≤ x+e) hy]
  simpa using cost x (x+e) t hx (by linarith) hy due

theorem flat (ab : a ≤ b) (he : 0 ≤ e) (hu : 0 ≤ u)
    (bound : ∀ x t, a ≤ x → x ≤ b → D x t → t ≤ u) :
    Bill D e a b ((b-a)*u) := by
  rw [sub_mul]
  refine support ab he (fun x => x*u)
    (fun _ _ _ le _ => mul_le_mul_of_nonneg_right le hu) ?_
  intro x y z low xy high due
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (bound x z low (xy.trans high) due) (sub_nonneg.mpr xy)

/-- Integral of the linear function taking costs u, v at the endpoints. -/
theorem trapezoid (ab : a < b) (he : 0 ≤ e) (hu : 0 ≤ u) (uv : u ≤ v)
    (bound : ∀ x t, a ≤ x → x ≤ b → D x t → (b-a)*(t-u) ≤ (x-a)*(v-u)) :
    Bill D e a b ((b-a)*(u+v)/2) := by
  have pos : 0 < b-a := sub_pos.mpr ab
  let P (x : ℚ) := ((x-a)*(b-a)*u+(x-a)^2*(v-u)/2)/(b-a)
  have sec (x y z : ℚ) (xy : x ≤ y)
      (cost : (b-a)*(z-u) ≤ (x-a)*(v-u)) : (y-x)*z ≤ P y - P x := by
    unfold P
    rw [← sub_div,le_div_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr xy),
      mul_nonneg (sq_nonneg (y-x)) (sub_nonneg.mpr uv)]
  refine (support (D := D) ab.le he P ?_ ?_).le ?_
  · intro x y low xy _
    have h := sec x y 0 xy (by
      linarith only [mul_nonneg pos.le hu,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr uv)])
    linarith only [h]
  · exact fun x y z hx xy hy due => sec x y z xy (bound x z hx (xy.trans hy) due)
  · unfold P
    rw [← sub_div,div_le_iff₀ pos]
    exact le_of_eq (by ring)

end CernyBudget
