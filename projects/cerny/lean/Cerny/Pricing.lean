module

public import Cerny.Arc

/-!
# Interval upper bounds on coefficients

When the defect lies between L and U, each coefficient multiplying the cost can be bounded at its
favorable endpoint. If the initial rank is small and the area is at least one eighth of it,
the entire cost may be bounded at the left endpoint.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

variable {L U A : ℚ}

def price (L U r A : ℚ) := (1-L)*(r*head U + tail L*A)

theorem Area.nonneg (h : Area D e c r l b A) (lt : c < 1) : 0 ≤ A := by
  obtain ⟨P,mono,v,_⟩ := h
  exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (mono (by norm_num : (0:ℚ) ≤ 1))).trans v)
    (sub_pos.mpr lt)

theorem Model.price_le (f : Model D e c) (low : 0 ≤ L) (lo : L ≤ c)
    (hi : c ≤ U) (non : 0 ≤ r) (h : Area D e c r 0 (1/2) A) :
    total c r A ≤ price L U r A := by
  have tail_le : tail c ≤ tail L := sub_le_sub_left (pow_le_pow_left₀ low lo 2) _
  have head_le : head c ≤ head U := by
    unfold head
    linarith only [pow_le_pow_left₀ f.pos hi 2]
  have ap := h.nonneg f.lt
  exact mul_le_mul (sub_le_sub_left lo _)
    (add_le_add (mul_le_mul_of_nonneg_left head_le non)
      (mul_le_mul_of_nonneg_right tail_le ap))
    (add_nonneg (mul_nonneg non (by unfold head; positivity))
      (mul_nonneg f.tail_pos.le ap)) (sub_nonneg.mpr (lo.trans f.lt.le))

theorem Model.left (f : Model D e c) (low : 0 ≤ L) (lo : L ≤ c)
    (non : 0 ≤ r) (enough : r/8 ≤ A) : total c r A ≤ total L r A := by
  have left := mul_le_mul_of_nonneg_left (raw_anti lo) non
  have right := mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left lo 1)
      (show tail c ≤ tail L from sub_le_sub_left (pow_le_pow_left₀ low lo 2) _)
      f.tail_pos.le (sub_nonneg.mpr (lo.trans f.lt.le))) (sub_nonneg.mpr enough)
  unfold total at *
  linarith only [left,right]

theorem Model.cover (f : Model D e c) (low : 0 ≤ L) (lo : L ≤ c)
    (hi : c ≤ U) (startle : g ≤ r) (non : 0 ≤ r) (h : Area D e c r 0 (1/2) A)
    (cost : price L U r A ≤ T) : Covers D e c g T :=
  ⟨r,A,startle,non,h,(f.price_le low lo hi non h).trans cost⟩

/-- Bounds cases such as small defect by this value in advance. -/
def goal : ℚ := 109777747/10^9

theorem outside (high : 1/2 ≤ c) :
    total c 1 (1/8) ≤ goal :=
  (raw_anti high).trans (by norm_num [goal,total,tail,head])

theorem Rule.lower_rank (f : Rule D e c R) (low : 1/50 ≤ c)
    (small : g ≤ 169/500) : Covers D e c g goal := by
  have h := f.plain f.no_late (by norm_num : (0:ℚ) ≤ 169/500)
    (by norm_num : (0:ℚ) ≤ 1/6) le_rfl le_rfl
  exact ⟨_,_,small,by norm_num,h,
    (f.toModel.left (by norm_num) low (by norm_num)
      (by norm_num [earlyArea,middle])).trans
      (by norm_num [goal,total,tail,head,earlyArea,middle])⟩

theorem Rule.very_low (f : Rule D e c R) (small : g ≤ 13/40) : Covers D e c g goal := by
  have h := f.plain f.no_late (by norm_num : (0:ℚ) ≤ 13/40)
    (by norm_num : (0:ℚ) ≤ 1/6) le_rfl le_rfl
  exact ⟨_,_,small,by norm_num,h,
    (f.toModel.left le_rfl f.pos (by norm_num) (by norm_num [earlyArea,middle])).trans
      (by norm_num [goal,total,tail,head,earlyArea,middle])⟩

theorem Rule.low_peak (f : Rule D e c R) (low : 1/50 ≤ c)
    (none : ¬Witness D c (1/500)) :
    Bill D e (start c 1) 1 goal := by
  have area := f.basic (r := 1) none (by norm_num) (by norm_num)
  refine (f.toModel.integrate zero_le_one area).le ?_
  have loose : 1/9+middle (1/500)+1/10^8 ≤ 111443/10^6 := by norm_num [middle]
  have cmp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left loose f.tail_pos.le) (sub_nonneg.mpr f.lt.le)
  unfold total tail head goal at *
  rcases le_total c (1/16) with small | middle
  · have bound := mul_le_mul_of_nonneg_left (show c*(1-c) ≤ 1/16 by
      linarith only [small,sq_nonneg c]) f.pos
    linarith only [cmp,bound,low]
  rcases le_total c (1/8) with small | large
  · have bound := mul_le_mul_of_nonneg_left (show c*(1-c) ≤ 1/8 by
      linarith only [small,sq_nonneg c]) f.pos
    linarith only [cmp,bound,middle]
  have bound := mul_le_mul_of_nonneg_left (show c*(1-c) ≤ 1/4 by
    linarith only [sq_nonneg (2*c-1)]) f.pos
  linarith only [cmp,bound,large]

end CernyBudget
