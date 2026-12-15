module

public import Cerny.Charges

/-!
# Bounding rank backwards from survival time and summing costs

Assume that whenever a set of defect x stays independent until time q, every left subinterval [z,q]
satisfies F(q)−F(z) ≥ (1−x)(q−z), with finitely many possible times.
Let P(x) be the maximum of F(z)−(1−x)z over all times z; then the maximizing time can be chosen
at least q, so the increments of P pay for the cost.
The function F may be chosen separately on each time range.
-/

@[expose] public section

namespace CernyBudget

open Finset

def Layer (D : ℚ → ℚ → Prop) (e a : ℚ) (price : ℚ → ℚ) (T : ℚ) : Prop :=
  ∃ P : ℚ → ℚ, Monotone P ∧ P 1 - P 0 ≤ T ∧
    ∀ x t, a ≤ x → x+e ≤ 1 → D x t → e*price t ≤ P (x+e) - P x

def Times (D : ℚ → ℚ → Prop) := ∃ S : Finset ℚ, ∀ x t, D x t → t ∈ S

variable {D : ℚ → ℚ → Prop} {e a l b c T U k : ℚ} {price cost : ℚ → ℚ}

theorem Layer.add (p : Layer D e a price T) (q : Layer D e a cost U) :
    Layer D e a (fun t => price t + cost t) (T+U) := by
  obtain ⟨P,h,m,w⟩ := p
  obtain ⟨Q,g,n,v⟩ := q
  refine ⟨fun x => P x + Q x,h.add g,?_,?_⟩
  · dsimp; linarith only [m,n]
  intro x t lo hi need
  dsimp
  linarith only [w x t lo hi need,v x t lo hi need]

theorem Layer.mul (p : Layer D e a price T) (pos : 0 ≤ k) :
    Layer D e a (fun t => k*price t) (k*T) := by
  obtain ⟨P,h,m,w⟩ := p
  refine ⟨fun x => k * P x,fun _ _ le => mul_le_mul_of_nonneg_left (h le) pos,?_,?_⟩
  · dsimp; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left m pos
  intro x t lo hi need
  dsimp
  linarith only [mul_le_mul_of_nonneg_left (w x t lo hi need) pos]

theorem Layer.bill (p : Layer D e a price T) (he : 0 ≤ e) (le : a ≤ 1)
    (sum : ∀ x t, a ≤ x → x+e ≤ 1 → D x t → t ≤ price t) :
    Bill D e a 1 T := by
  obtain ⟨P,h,m,w⟩ := p
  exact ⟨le,P,h,m,fun x t lo hi need => (mul_le_mul_of_nonneg_left
    (sum x t lo hi need) he).trans (w x t lo hi need)⟩

/-- Adjoins 0 to the candidate times and takes the upper envelope of finitely many linear functions. -/
theorem vertical (fin : Times D) (he : 0 ≤ e) (F : ℚ → ℚ) (init : F 0 = 0)
    (pos : ∀ t, 0 ≤ price t) (cap : ∀ t, price t ≤ b)
    (area : ∀ z, 0 ≤ z → z ≤ b → F z ≤ T)
    (rise : ∀ x t, a ≤ x → x+e ≤ 1 → D x t →
      ∀ z, 0 ≤ z → z ≤ price t → (1-x)*(price t-z) ≤ F (price t)-F z) :
    Layer D e a price T := by
  obtain ⟨S,all⟩ := fin
  let R := insert 0 (S.image price)
  have zero : 0 ∈ R := mem_insert_self _ _
  have range (z) (hz : z ∈ R) : 0 ≤ z ∧ z ≤ b := by
    rcases mem_insert.mp hz with e|h
    · exact e.symm ▸ And.intro le_rfl ((pos 0).trans (cap 0))
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact ⟨pos u,cap u⟩
  let H (x z : ℚ) := F z - (1-x)*z
  choose q mem largest using fun x => exists_max_image R (H x) ⟨0,zero⟩
  let P (x) := H x (q x)
  have big (x z : ℚ) (hz : z ∈ R) : F z-(1-x)*z ≤ P x := largest x z hz
  have inc (x z u : ℚ) (hz : z ∈ R) :
      H x z + u*z ≤ P (x+u) := by
    unfold H
    linarith only [big (x+u) z hz]
  refine ⟨P,?_,?_,?_⟩
  · intro x y xy
    have pos := (range _ (mem x)).1
    change H x (q x) ≤ _
    unfold H
    linarith only [big y _ (mem x),mul_le_mul_of_nonneg_right xy pos]
  · have hi := range _ (mem 1)
    have low := big 0 0 zero
    rw [init] at low
    change F (q 1)-(1-1)*q 1-P 0 ≤ _
    linarith only [area _ hi.1 hi.2,low]
  intro x t lo hi need
  have eq : P x = F (q x)-(1-x)*q x := rfl
  rcases le_total (q x) (price t) with left|right
  · have h := rise x t lo hi need _ (range _ (mem x)).1 left
    have k := inc x (price t) e (mem_insert_of_mem (mem_image_of_mem _ (all x t need)))
    unfold H at k
    linarith only [h,k,eq]
  · have k := inc x _ e (mem x)
    change P x + e*q x ≤ _ at k
    linarith only [k,mul_le_mul_of_nonneg_left right he]

def band (l b t : ℚ) := max 0 (min b t - l)

theorem band_pos (l b t : ℚ) : 0 ≤ band l b t := le_max_left _ _

theorem band_le (lb : l ≤ b) (t : ℚ) : band l b t ≤ b-l :=
  max_le (sub_nonneg.mpr lb) (by linarith only [min_le_left b t])

theorem band_add (lb : l ≤ b) (bc : b ≤ c) (t : ℚ) :
    band l b t + band b c t = band l c t := by
  unfold band
  simp only [max_def,min_def]
  split_ifs <;> linarith

variable {α Q X : Type*} [Fintype Q] {M : DFA α Q} {ι : X → Q} {J : ℕ}

theorem finite (hsync : CernyReturn.Sync M) : Times (Due M ι J) := by
  refine ⟨(range (Fintype.card Q^2+1)).image (fun L : ℕ =>
    (L:ℚ)/(Fintype.card Q:ℚ)^2-21/(J:ℚ)),?_⟩
  rintro x t ⟨S,L,hs,_,ind,_,rfl⟩
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hs
  have lt : L < Fintype.card Q^2 :=
    lt_of_not_ge (fun h => ind _ hu _ hv ne ((CernyRanks.pair_time M hsync _ _).mono h))
  exact mem_image_of_mem _ (mem_range.mpr (by omega : L < Fintype.card Q^2+1))

end CernyBudget
