module

public import Cerny.Bills

/-!
# Obtaining a Reset Word from Combined Interval Bounds

Cost accounting is governed by the survival time of independent sets.
Arbitrary prefix lengths are counted separately; even a prefix of 6Jn² letters is negligible for n ≥ J³.
-/

@[expose] public section

namespace CernyBudget

open Finset CernyRanks CernyGreedy CernyIntervals
open CernyDegree CernyReturn CernyThreshold CernyResolution CernyTransport
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {J n r s : ℕ} {w v z : List α} {a T : ℚ}

def Due (M : DFA α Q) (ι : X → Q) (J : ℕ) (x t : ℚ) : Prop :=
  ∃ S : Finset X, ∃ L : ℕ,
    1 < S.card ∧ 2 * Fintype.card Q ≤ S.card * J ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Merges M L (ι u) (ι v)) ∧
    x = defect (Fintype.card Q) S.card ∧
    t = (L:ℚ)/(Fintype.card Q:ℚ)^2 - 21/(J:ℚ)

omit [DecidableEq Q] [DecidableEq X] in
theorem limit (hsync : Sync M) (x t : ℚ) (due : Due M ι J x t) : t ≤ 1 := by
  obtain ⟨S,L,hs,_,ind,_,rfl⟩ := due
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hs
  have lt : L < Fintype.card Q^2 :=
    lt_of_not_ge (fun h => ind _ hu _ hv ne ((pair_time M hsync _ _).mono h))
  have pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  refine (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr ?_)
  exact_mod_cast lt.le

private theorem one (np : 0 < n) (le : r ≤ n) (lt : s < r) :
    defect n r + 1/(n:ℚ) ≤ defect n s := by
  rw [defect,defect,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast (show n-r+1 ≤ n-s by omega)

theorem initial_cost (hj : 100 ≤ J) (hn : J^3 ≤ n) (len : r ≤ J*(6*n^2)) :
    (r:ℚ) ≤ (1/(J:ℚ))*(n:ℚ)^3 := by
  have le : 6*J^2 ≤ n := by
    apply le_trans _ hn
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast (show r*J ≤ n^3 by
    nlinarith only [Nat.mul_le_mul_right J len,Nat.mul_le_mul_right (n^2) le])

private theorem cost {P : ℚ → ℚ} (np : 0 < n) (hj : 100 ≤ J)
    (inc : Monotone P) (le : r ≤ n) (lt : s < r)
    (pay : (w.length:ℚ)/(n:ℚ)^2 ≤
      (P (defect n r + 1/(n:ℚ)) - P (defect n r))*n + 22/(J:ℚ)) :
    (w.length:ℚ) ≤ (P (defect n s) - P (defect n r) +
      22*(1/(J:ℚ))*(defect n s - defect n r)) * (n:ℚ)^3 := by
  have gap := one np le lt
  have bound : 1 ≤ (defect n s - defect n r)*n := by
    rw [← div_le_iff₀ (by positivity : 0 < (n:ℚ))]
    linarith only [gap]
  have h := (div_le_iff₀ (by positivity : 0 < (n:ℚ)^2)).mp pay
  rw [show (22:ℚ)/J = 22*(1/(J:ℚ)) by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_right (inc gap) (show 0 ≤ (n:ℚ)^3 by positivity),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ 1/(J:ℚ)*(n:ℚ)^2 by positivity)]

set_option maxHeartbeats 600000 in
theorem after_prefix (hj : 100 ≤ J)
    (st : Stable M v (2*(resolution J)+2) (divisions (resolution J)) J)
    (p : Core M ι π v) (hsync : Sync M)
    (start : a ≤ defect (Fintype.card Q) (states M z).card)
    (total : Bill (Due M ι J) (1/(Fintype.card Q:ℚ)) a 1 T) :
    ∃ w : List α, (w.length:ℚ) ≤ z.length + (T+24/(J:ℚ))*(Fintype.card Q:ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  let n := Fintype.card Q
  let e := 1/(n:ℚ)
  let d := 1/(J:ℚ)
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨_,P,inc,spent,cover⟩ := total
  let price (r : ℕ) := if a ≤ defect n r then (P (defect n r + e) - P (defect n r))*n else 1
  let H (x : ℚ) := max 0 (x-(1-2*d))
  let V (x : ℚ) := P x + 22*d*x + H x
  have hm : Monotone H := fun _ _ xy => max_le_max le_rfl (by linarith)
  have mono : Monotone V := (inc.add (fun _ _ xy => mul_le_mul_of_nonneg_left xy
    (show 0 ≤ 22*d by positivity) : Monotone (fun x => 22*d*x))).add hm
  have h0 (r) (_ : r ≤ Fintype.card Q) : 0 ≤ price r := by
    unfold price
    split
    · exact mul_nonneg (sub_nonneg.mpr (inc (le_add_of_nonneg_right (by unfold e; positivity)))) (by positivity)
    · exact zero_le_one
  have bound {L : ℕ} (S : Finset X) (hs : 1 < S.card) (big : 2*n ≤ S.card*J)
      (ind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
      (L:ℚ)/(n:ℚ)^2 ≤ price S.card + 21/(J:ℚ) := by
    unfold price
    by_cases h : a ≤ defect n S.card
    · rw [ite_eq_left h]
      have sn : S.card ≤ n := by
        rw [← card_image_of_injective S p.inj]
        exact card_le_univ _
      have le := (one np sn (show 0 < S.card by omega)).trans (defect_le_one np _)
      have past := cover _ _ h le ⟨S,L,hs,big,ind,rfl,rfl⟩
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at past
      rw [← one_div] at past
      exact sub_le_iff_le_add.mp past
    · rw [ite_eq_right h]
      exact sub_le_iff_le_add.mp (limit (ι := ι) (J := J) hsync _ _ ⟨S,L,hs,big,ind,rfl,rfl⟩)
  have work (S : Finset Q) (hr : S.card ≤ (states M z).card) (hs : 1 < S.card) :
      ∃ w : List α, (run M S w).card < S.card ∧
        (w.length:ℚ) ≤ (V (defect n (run M S w).card) - V (defect n S.card))*(n:ℚ)^3 := by
    have sn : S.card ≤ n := card_le_univ _
    have lo : a ≤ defect n S.card := start.trans
      (CernyRates.fraction_mono np hr)
    by_cases big : 2*n ≤ S.card*J
    · obtain ⟨w,hw,cw⟩ := CernyCompression.compress_before
        (priceAt := fun i => price i + 21/(J:ℚ)) p hsync
        (fun i h => add_nonneg (h0 i h) (by positivity)) bound S hs big
      have step : (v.length+1:ℚ)/(n:ℚ)^2 ≤ 1/(J:ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
        have sh : J*spanTime n J v.length ≤ n^2 := st.bounded
        have l := span_large (by omega : 0 < J) n v.length
        exact_mod_cast (Nat.mul_le_mul_left J (show v.length+1 ≤ spanTime n J v.length by omega)).trans sh
      have h := cw.trans (add_le_add le_rfl step)
      rw [add_assoc,show (21:ℚ)/J+1/J = 22/(J:ℚ) by ring] at h
      dsimp only [price] at h
      rw [ite_eq_left lo] at h
      refine ⟨w,hw,(cost np hj inc sn hw h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      unfold V d
      linarith only [hm (increase n hw)]
    · obtain ⟨w,cw,hw⟩ := CernyRanks.drop M hsync S hs
      have low : 1-2*d ≤ defect n S.card := last_range np (by omega) sn (not_le.mp big)
      refine ⟨w,hw,pay (a := 1) np sn hw ?_ ?_⟩
      · rw [div_le_one (by positivity)]
        exact_mod_cast cw
      have le := increase n hw
      unfold V H
      rw [max_eq_right (sub_nonneg.mpr (low.trans le)),max_eq_right (sub_nonneg.mpr low)]
      linarith only [inc le,mul_le_mul_of_nonneg_left le hd]
  obtain ⟨w,cw,q,reset⟩ := finish M V mono np _ work (states M z)
    (states_nonempty M z) le_rfl
  refine ⟨z ++ w,?_,q,?_⟩
  · have area : V 1 - V (defect n (states M z).card) ≤ T + 24*d := by
      refine (sub_le_sub_left (mono (defect_nonneg n (states M z).card)) _).trans ?_
      unfold V H
      rw [max_eq_right (by linarith : 0 ≤ 1-(1-2*d))]
      linarith only [spent,le_max_left 0 (0-(1-2*d))]
    rw [List.length_append,Nat.cast_add,show 24/(J:ℚ) = 24*d by unfold d; ring]
    exact add_le_add le_rfl (cw.trans (mul_le_mul_of_nonneg_right area (by positivity)))
  · intro x
    rw [DFA.evalFrom_of_append]
    exact reset _ (mem_image_of_mem _ (mem_univ x))

theorem realize (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(resolution J)+2) (divisions (resolution J)) J)
    (p : Core M ι π v) (hsync : Sync M)
    (hz : z.length ≤ J*(6*Fintype.card Q^2))
    (start : a ≤ defect (Fintype.card Q) (states M z).card)
    (total : Bill (Due M ι J) (1/(Fintype.card Q:ℚ)) a 1 T) :
    ∃ w : List α, (w.length:ℚ) ≤ (T+25/(J:ℚ))*(Fintype.card Q:ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  obtain ⟨w,cost,q,h⟩ := after_prefix hj st p hsync start total
  refine ⟨w,?_,q,h⟩
  exact (cost.trans (add_le_add (initial_cost hj hn hz) le_rfl)).trans_eq (by ring)

end CernyBudget
