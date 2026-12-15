module

public import Cerny.ContactMove
import Mathlib.Algebra.BigOperators.Field

/-!
# Testing Two Sets of Different Sizes

Taking sample-index and vertex pairs as new vertices expresses the average intersection
as rectangle edge counts. Restricting to indices with positive discrepancy distinguishes the two sets.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

variable [DecidableEq I]

private def weight (r : ℚ) (I : Type*) [Fintype I] := r/(Fintype.card I:ℚ)

private def grid (F : I → Finset V) (p : I × V) := (univ : Finset I) ×ˢ F p.1

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
private theorem product_mass (r : ℚ) (B : Finset V) :
    mass (weight r I) ((univ : Finset I) ×ˢ B) = mass r B := by
  have ip : 0 < (Fintype.card I:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mass,card_product,card_univ,Nat.cast_mul,weight,← mul_assoc,div_mul_cancel₀ _ ip.ne']
  rfl

private theorem query (r : ℚ) (F : I → Finset V) (T : Finset I) (A : Finset V) :
    links (weight r I) (grid F) (T ×ˢ univ) (univ ×ˢ A) =
      mass r (univ : Finset V) * (∑ i ∈ T, mass r (A ∩ F i)) / Fintype.card I := by
  have row (i : I) (x : V) : mass (weight r I) (grid F (i,x) ∩ (univ ×ˢ A)) =
      mass r (A ∩ F i) := by
    rw [show grid F (i,x) ∩ (univ ×ˢ A) = (univ : Finset I) ×ˢ (A ∩ F i) by
      ext; simp [grid,and_comm],product_mass]
  rw [links,sum_product]
  simp_rw [row,sum_const,nsmul_eq_mul]
  rw [← mul_sum,weight]
  unfold mass
  ring

private theorem detect (r : ℚ) (F : I → Finset V) (A B : Finset V) :
    ∃ T : Finset (I × V),
      links (weight r I) (grid F) T (univ ×ˢ A) - links (weight r I) (grid F) T (univ ×ˢ B) =
        mass r (univ : Finset V) * avg (fun i => max 0 (mass r (A ∩ F i)-mass r (B ∩ F i))) := by
  let T := univ.filter fun i => 0 ≤ mass r (A ∩ F i)-mass r (B ∩ F i)
  refine ⟨T ×ˢ univ,?_⟩
  rw [query,query,← sub_div,← mul_sub,← sum_sub_distrib,avg,← mul_div_assoc]
  have eq (x : ℚ) : max 0 x = if 0 ≤ x then x else 0 := max_def 0 x
  simp_rw [eq]
  rw [← sum_filter]

omit [DecidableEq I] in
theorem packing {L : Type*} [Fintype L] (hr : 0 < r) (top : μ ≤ 1)
    (T : L → Finset V)
    (far : ∀ i j, i ≠ j →
      sep ≤ μ * avg (fun k => max 0 (mass r (T i ∩ F k)-mass r (T j ∩ F k)))) :
    Fintype.card L ≤ CernyLinkPacking.bound sep := by
  classical
  have whole : mass (weight r I) (univ : Finset (I × V)) ≤ 1 := by
    rw [← univ_product_univ,product_mass]
    exact top
  apply CernyLinkPacking.single (G := grid F) (by unfold weight; positivity)
    whole (by norm_num [sep]) (fun i => univ ×ˢ T i)
  intro i j ne
  obtain ⟨D,eq⟩ := detect r F (T i) (T j)
  exact ⟨D,(far i j ne).trans (eq.ge.trans (le_abs_self _))⟩

end CernyContact
