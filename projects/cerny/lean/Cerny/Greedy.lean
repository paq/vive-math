module

public import Cerny.Ranks
public import Cerny.Potential

/-!
# Building a Reset Word from Stepwise Compression

When r of n states remain, let the defect ratio be x = (n-r)/n.
Each compression increases x by at least 1/n. Bound the cost by the potential increment,
and apply the standard pairwise-merging bound to the small remaining set.
-/

@[expose] public section

namespace CernyGreedy
open CernyRanks CernyPotential CernyReturn Finset

def defect (n r : ℕ) : ℚ := (↑(n-r) : ℚ)/n

def price (b c δ x : ℚ) : ℚ :=
  if x < (1+c)/2 - δ then early b c else tail c x

/-- 15δ absorbs the per-step error, and the last term covers the cost after shrinking below 2δn states. -/
private def Φ (b c δ x : ℚ) : ℚ :=
  F b c δ x + 15*δ*x + max 0 (x - (1-2*δ))

variable {b c δ x y : ℚ} {n r s J : ℕ}

theorem defect_nonneg (n r : ℕ) : 0 ≤ defect n r := by
  unfold defect
  positivity

theorem defect_le_one (hn : 0 < n) (r : ℕ) : defect n r ≤ 1 := by
  unfold defect
  rw [div_le_iff₀ (show 0 < (n : ℚ) by positivity), one_mul]
  exact_mod_cast Nat.sub_le n r

private theorem increase (n : ℕ) (hs : s < r) : defect n r ≤ defect n s := by
  unfold defect
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.sub_le_sub_left hs.le n

private theorem last_range (hn : 0 < n) (hJ : 0 < J) (hr : r ≤ n) (small : r * J < 2*n) :
    1 - 2*(1/(J : ℚ)) ≤ defect n r := by
  have h : (r : ℚ) ≤ 2*(1/(J : ℚ))*n := by
    rw [show 2*(1/(J : ℚ))*n = 2*n/(J : ℚ) by ring]
    apply (le_div_iff₀ (show 0 < (J : ℚ) by positivity)).mpr
    exact_mod_cast small.le
  unfold defect
  rw [Nat.cast_sub hr, le_div_iff₀ (show 0 < (n : ℚ) by positivity)]
  linarith only [h]

private theorem phi_mono (hc : 0 ≤ c) (hδ : 0 ≤ δ) : Monotone (Φ b c δ) := by
  intro x y hxy
  exact add_le_add (add_le_add (F_mono hc hxy)
    (mul_le_mul_of_nonneg_left hxy (by positivity))) (max_le_max le_rfl (by linarith))

private theorem phi_step (hc : 0 ≤ c) (hxy : x ≤ y) :
    (y-x) * (price b c δ x + 15*δ) ≤ Φ b c δ y - Φ b c δ x := by
  have h : (y-x) * price b c δ x ≤ F b c δ y - F b c δ x := by
    unfold price
    split
    · simpa only [add_sub_cancel] using
        early_le (b := b) (δ := δ) (x := x) hc (sub_nonneg.mpr hxy)
    · rename_i he
      simpa only [add_sub_cancel] using
        tail_le (b := b) hc (sub_nonneg.mpr hxy) (le_of_not_gt he)
  have hmax : max 0 (x - (1-2*δ)) ≤ max 0 (y - (1-2*δ)) :=
    max_le_max le_rfl (by linarith)
  unfold Φ
  linarith only [h, hmax]

private theorem phi_last (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hxy : x ≤ y) (hx : 1-2*δ ≤ x) :
    (y-x) * 1 ≤ Φ b c δ y - Φ b c δ x := by
  unfold Φ
  rw [max_eq_right (sub_nonneg.mpr (hx.trans hxy)), max_eq_right (sub_nonneg.mpr hx)]
  linarith only [F_mono (b := b) (δ := δ) hc hxy,
    mul_le_mul_of_nonneg_left hxy hδ]

private theorem phi_total (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    Φ b c δ 1 - Φ b c δ b ≤ 9/70 + 18*δ := by
  unfold Φ
  rw [max_eq_right (by linarith : 0 ≤ 1 - (1-2*δ))]
  linarith only [total_le hc hcb hb hδ, mul_nonneg hδ (hc.trans hcb),
    le_max_left 0 (b - (1-2*δ))]

/-- Even when multiple states merge in one step, the cost is paid by the potential difference. -/
private theorem pay {l : ℕ} {a : ℚ} {P : ℚ → ℚ} (hn : 0 < n) (hr : r ≤ n) (hs : s < r)
    (cost : (l : ℚ) / (n : ℚ)^2 ≤ a)
    (step : (defect n s - defect n r) * a ≤ P (defect n s) - P (defect n r)) :
    (l : ℚ) ≤ (P (defect n s) - P (defect n r)) * (n : ℚ)^3 := by
  have hp : 0 < (n : ℚ) := by positivity
  have one : 1 ≤ (defect n s - defect n r) * n := by
    unfold defect
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', le_sub_iff_add_le]
    exact_mod_cast (show 1 + (n-r) ≤ n-s by omega)
  have ha : 0 ≤ a := (show 0 ≤ (l : ℚ) / (n : ℚ)^2 by positivity).trans cost
  have scaled : a ≤ (defect n s - defect n r) * a * n := by
    linarith only [mul_le_mul_of_nonneg_left one ha]
  have bound := cost.trans (scaled.trans (mul_le_mul_of_nonneg_right step hp.le))
  apply (div_le_iff₀ (show 0 < (n : ℚ)^2 by positivity)).mp at bound
  linarith only [bound]

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

/-- Sum the per-step upper bounds; intermediate sets need not be subsets of the initial set. -/
private theorem finish (P : ℚ → ℚ) (mono : Monotone P) (hn : 0 < Fintype.card Q) (r : ℕ)
    (step : ∀ S : Finset Q, S.card ≤ r → 1 < S.card →
      ∃ w : List α, (run M S w).card < S.card ∧
        (w.length : ℚ) ≤ (P (defect (Fintype.card Q) (run M S w).card) -
          P (defect (Fintype.card Q) S.card)) * (Fintype.card Q : ℚ)^3)
    (S : Finset Q) (hne : S.Nonempty) (hr : S.card ≤ r) :
    ∃ w : List α, (w.length : ℚ) ≤ (P 1 - P (defect (Fintype.card Q) S.card)) *
      (Fintype.card Q : ℚ)^3 ∧ ∃ q, ∀ x ∈ S, M.evalFrom x w = q := by
  induction S using (measure (fun T : Finset Q => T.card)).wf.induction with
  | h S ih =>
    by_cases hs : 1 < S.card
    · obtain ⟨u, hu, cu⟩ := step S hr hs
      obtain ⟨w, cw, q, hw⟩ := ih (run M S u) hu (run_nonempty M hne u) (hu.le.trans hr)
      refine ⟨u ++ w, ?_, q, fun x hx => ?_⟩
      · rw [List.length_append, Nat.cast_add]
        linarith only [cu, cw]
      · rw [DFA.evalFrom_of_append]
        exact hw _ (mem_image_of_mem _ hx)
    · have hp := card_pos.mpr hne
      obtain ⟨q, hq⟩ := card_eq_one.mp (show S.card = 1 by omega)
      refine ⟨[], ?_, q, fun x hx => ?_⟩
      · rw [List.length_nil, Nat.cast_zero]
        exact mul_nonneg (sub_nonneg.mpr (mono (defect_le_one hn _))) (by positivity)
      · simpa [hq] using hx

/-- Total reset word length combining the initial word v, main compression, and final small-set compression. -/
theorem greedy (hsync : Sync M) (J : ℕ) (hJ : 100 ≤ J) (hn : J ≤ Fintype.card Q)
    (v : List α) (hv : v.length ≤ 2*Fintype.card Q^2) (c : ℚ) (hc : 0 ≤ c)
    (hcb : c ≤ defect (Fintype.card Q) (states M v).card)
    (step : ∀ S : Finset Q, S.card ≤ (states M v).card → 1 < S.card →
      2 * Fintype.card Q ≤ S.card * J → ∃ w : List α, (run M S w).card < S.card ∧
        (w.length : ℚ) / (Fintype.card Q : ℚ)^2 ≤
          price (defect (Fintype.card Q) (states M v).card) c (1/(J:ℚ))
            (defect (Fintype.card Q) S.card) + 15/(J:ℚ)) :
    ∃ w : List α, (w.length : ℚ) ≤ (9/70 + 20/(J:ℚ)) * (Fintype.card Q : ℚ)^3 ∧
      ∃ q, ∀ x, M.evalFrom x w = q := by
  let n := Fintype.card Q
  let b := defect n (states M v).card
  let δ : ℚ := 1/(J:ℚ)
  have np : 0 < n := by unfold n; omega
  have jp : 0 < (J : ℚ) := by exact_mod_cast (show 0 < J by omega)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have work (S : Finset Q) (hr : S.card ≤ (states M v).card) (hs : 1 < S.card) :
      ∃ w : List α, (run M S w).card < S.card ∧
        (w.length : ℚ) ≤ (Φ b c δ (defect n (run M S w).card) -
          Φ b c δ (defect n S.card)) * (n : ℚ)^3 := by
    have cap : S.card ≤ n := card_le_univ _
    by_cases big : 2*n ≤ S.card*J
    · obtain ⟨w, hw, cost⟩ := step S hr hs big
      refine ⟨w, hw, pay np cap hw ?_ (phi_step hc (increase n hw))⟩
      change _ ≤ price b c δ (defect n S.card) + 15/(J : ℚ) at cost
      rwa [show 15*δ = 15/(J : ℚ) by unfold δ; ring]
    · obtain ⟨w, cost, hw⟩ := CernyRanks.drop M hsync S hs
      have low : 1-2*δ ≤ defect n S.card :=
        last_range np (by omega) cap (lt_of_not_ge big)
      refine ⟨w, hw, pay np cap hw ?_ (phi_last hc hd (increase n hw) low)⟩
      rw [div_le_iff₀ (show 0 < (n : ℚ)^2 by positivity), one_mul]
      exact_mod_cast cost
  obtain ⟨w, cost, q, hq⟩ :=
    finish M (Φ b c δ) (phi_mono hc hd) np _ work (states M v) (states_nonempty M v) le_rfl
  refine ⟨v ++ w, ?_, q, fun x => ?_⟩
  · have aux : 1 ≤ δ * n := by
      unfold δ
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ jp, one_mul]
      exact_mod_cast hn
    have vc : (v.length : ℚ) ≤ 2 * (n : ℚ)^2 := by exact_mod_cast hv
    have tot : Φ b c δ 1 - Φ b c δ b ≤ 9/70 + 18*δ :=
      phi_total hc hcb (defect_le_one np _) hd
    change (w.length : ℚ) ≤ (Φ b c δ 1 - Φ b c δ b) * (n : ℚ)^3 at cost
    rw [List.length_append, Nat.cast_add, show 20/(J : ℚ) = 20*δ by unfold δ; ring]
    change _ ≤ (9/70 + 20*δ) * (n : ℚ)^3
    linarith only [vc, cost, mul_le_mul_of_nonneg_right aux (sq_nonneg (n : ℚ)),
      mul_le_mul_of_nonneg_right tot (show 0 ≤ (n : ℚ)^3 by positivity)]
  · rw [DFA.evalFrom_of_append]
    exact hq _ (mem_image_of_mem _ (mem_univ x))

end CernyGreedy
