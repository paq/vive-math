module

public import Cerny.RandomBlocks
import Mathlib.Tactic.FieldSimp

/-!
# Word Distributions Independent of the Target Partition

Fix a set of starting states X. There exist at most n words of length less than n
such that, for any target set B, some word in the family sends a number of starting states
other than 1 into B. This family depends neither on B nor on any suffix word inserted before B.
-/

@[expose] public section

namespace CernyBlockBasis

open Finset CernyRanks CernyReturn CernyFixedReduction CernyOverlay CernyRandomBlocks
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (S : Finset Q)
local notation "n" => Fintype.card Q

def test (w : List α) (f : Q → ℚ) : ℚ := ∑ x ∈ S, f (M.evalFrom x w)

def row (w : List α) (q : Q) : ℚ := ∑ x ∈ S, if M.evalFrom x w = q then 1 else 0

private theorem pairing (w : List α) (f : Q → ℚ) :
    ∑ q, row M S w q * f q = test M S w f := by
  simp only [row,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp [test]

variable {M S}

theorem probes (hs : Sync M) (sc : Strong α Q M) (non : S.Nonempty) :
    ∃ W : Finset (List α), W.card ≤ n ∧ (∀ w ∈ W, w.length < n) ∧
      ∀ f : Q → ℚ, (∃ p, f p ≠ 0) → ∃ w ∈ W, test M S w f ≠ 0 := by
  let R := row M S '' {w : List α | w.length < n}
  obtain ⟨A,sub,span,li⟩ := exists_linearIndependent ℚ R
  let : Fintype ↥A := @Fintype.ofFinite _ li.finite
  have size := li.fintype_card_le_finrank
  rw [Module.finrank_pi] at size
  have src (i : ↥A) : ∃ w : List α, w.length < n ∧ row M S w = i.val := sub i.property
  choose w small eq using src
  refine ⟨univ.image w,card_image_le.trans (by rwa [card_univ]),?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact small i
  · rintro f ⟨p,hp⟩
    obtain ⟨z,x,reset⟩ := hs
    obtain ⟨u,h⟩ := sc x p
    have some : ∃ z, test M S z f ≠ 0 := by
      have s : S.card ≠ 0 := (card_pos.mpr non).ne'
      exact ⟨z++u,by simp [test,DFA.evalFrom_of_append,reset,h,hp,s]⟩
    obtain ⟨z,l,hit⟩ := short_detect M S id f some
    change test M S z f ≠ 0 at hit
    by_contra! all
    have mem : row M S z ∈ Submodule.span ℚ A := by
      rw [span]
      exact Submodule.subset_span ⟨z,l,rfl⟩
    apply hit
    rw [← pairing]
    generalize row M S z = r at mem ⊢
    induction mem using Submodule.span_induction with
    | mem r hr =>
      let i : ↥A := ⟨r,hr⟩
      have t := all (w i) (mem_image_of_mem _ (mem_univ _))
      rw [← pairing,eq] at t
      exact t
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul,sum_add_distrib,hx,hy]
    | smul a x _ hx => simp [mul_assoc,← mul_sum,hx]

/-- Both the target set B and the target count r may be chosen after the distribution is fixed. -/
theorem arbitrary (hs : Sync M) (sc : Strong α Q M) (non : S.Nonempty) :
    ∃ P : Mix α, P.words.card ≤ n ∧ Short P (n-1) ∧
      ∀ (B : Finset Q) (r : ℕ), 0 < r → r < S.card → 1/(n:ℝ) ≤ P.mean fun w =>
        if (CernyTrace.pre M S B w).card ≠ r then 1 else 0 := by
  obtain ⟨W,size,small,each⟩ := probes hs sc non
  have wp : (0:ℝ) < W.card := by
    obtain ⟨w,hw,_⟩ := each (fun _ => 1) ⟨M.start,one_ne_zero⟩
    exact_mod_cast card_pos.mpr (show W.Nonempty from ⟨w,hw⟩)
  let P : Mix α := ⟨W,fun _ => 1/(W.card:ℝ),fun _ _ => by positivity,
    by rw [sum_const,nsmul_eq_mul]; field_simp⟩
  refine ⟨P,size,fun w hw => Nat.le_sub_one_of_lt (small w hw),?_⟩
  intro B r hr top
  let f (q : Q) : ℚ := (if q ∈ B then (S.card:ℚ) else 0) - r
  have nz : f M.start ≠ 0 := by
    have h : (r:ℚ) < S.card := by exact_mod_cast top
    have p : 0 < (r:ℚ) := by exact_mod_cast hr
    unfold f
    split <;> linarith
  obtain ⟨w,hw,hit⟩ := each f ⟨M.start,nz⟩
  have bad : (CernyTrace.pre M S B w).card ≠ r := by
    intro one
    apply hit
    simp only [test,f,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    unfold CernyTrace.pre at one
    rw [one,mul_comm,sub_self]
  have lo : 1/(n:ℝ) ≤ 1/(W.card:ℝ) :=
    one_div_le_one_div_of_le wp (by exact_mod_cast size)
  apply le_trans lo
  refine le_trans ?_ (single_le_sum (s := P.words) (a := w)
    (f := fun u => P.p u * if (CernyTrace.pre M S B u).card ≠ r then 1 else 0)
    (fun u hu => mul_nonneg (P.pos u hu) (by split <;> norm_num)) hw)
  simp [P,bad]

/-- The same distribution works simultaneously for all subsets. -/
theorem all_sets (hs : Sync M) (sc : Strong α Q M) (many : 2 ≤ S.card) :
    ∃ P : Mix α, P.words.card ≤ n ∧ Short P (n-1) ∧
      ∀ B : Finset Q, 1/(n:ℝ) ≤ P.mean fun w =>
        if (CernyTrace.pre M S B w).card ≠ 1 then 1 else 0 := by
  obtain ⟨P,t,l,hit⟩ := arbitrary hs sc (card_pos.mp (show 0 < S.card by omega))
  exact ⟨P,t,l,fun B => hit B 1 one_pos many⟩

/-- Starting from all states, the distribution breaks the cardinality of every proper nonempty subset.
    This distribution can also be chosen before specifying the partition. -/
theorem sizes (hs : Sync M) (sc : Strong α Q M) :
    ∃ P : Mix α, P.words.card ≤ n ∧ Short P (n-1) ∧
      ∀ B : Finset Q, B.Nonempty → (∃ q, q ∉ B) →
        1/(n:ℝ) ≤ P.mean fun w =>
          if (CernyTrace.pre M univ B w).card ≠ B.card then 1 else 0 := by
  obtain ⟨P,t,l,hit⟩ := arbitrary hs sc (show (univ : Finset Q).Nonempty from ⟨M.start,mem_univ _⟩)
  refine ⟨P,t,l,?_⟩
  rintro B non ⟨q,hq⟩
  exact hit B B.card (card_pos.mpr non) (card_lt_card ⟨subset_univ _,fun sub => hq (sub (mem_univ q))⟩)

end CernyBlockBasis
