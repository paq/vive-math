module

public import Cerny.Profile

/-!
# Words Whose Images Hardly Shrink Under Short Extensions

Assume synchronization requires at least n³/K letters. Let r(v) denote the rank of v,
and choose v minimizing n²r(v) + 2K|v|. Its image has size at least n/(2K), and placing
weight 1 on each state of that image ensures that for every word w, the total gain plus
4K|w|/n² is at least n/(2K).
-/

@[expose] public section

namespace CernyProfile

open Finset CernyRanks CernyReturn
open scoped Classical

private theorem finish {α Q : Type*} [Fintype Q]
    (M : DFA α Q) (hs : Sync M) (S : Finset Q) :
    ∃ w : List α, w.length ≤ S.card * Fintype.card Q ^ 2 ∧
      ∀ x ∈ S, ∀ y ∈ S, M.evalFrom x w = M.evalFrom y w := by
  obtain ⟨w, hw, one⟩ := CernyReduction.compress M hs S S.card (by omega)
  exact ⟨w, hw, fun _ hx _ hy => card_le_one_iff.mp one
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)⟩

/-- Bounds the rank drop from prepending u and appending w to v in terms of their lengths. -/
theorem hard {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hs : Sync M) (K : ℕ) (hk : 1 ≤ K)
    (slow : ∀ w : List α, (∃ q, ∀ p, M.evalFrom p w = q) → Fintype.card Q ^ 3 ≤ K * w.length) :
    ∃ v : List α, Fintype.card Q ≤ 2*K*(states M v).card ∧
      ∀ u w : List α, (Fintype.card Q)^2 * (states M v).card ≤
        (Fintype.card Q)^2 * (states M (u ++ v ++ w)).card + 2*K*(u.length + w.length) := by
  let n := Fintype.card Q
  let cost (v : List α) := n^2 * (states M v).card + 2*K*v.length
  have ex : ∃ k, ∃ v, cost v = k := ⟨_, [], rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec ex
  have best (w : List α) : cost v ≤ cost w := hv.le.trans (Nat.find_min' ex ⟨w, rfl⟩)
  refine ⟨v, ?_, fun u w => ?_⟩
  · have short : 2*K*v.length ≤ n^3 := by
      calc
        _ ≤ cost v := Nat.le_add_left _ _
        _ ≤ cost [] := best []
        _ = n^3 := by simp [cost, states, run, n, pow_succ]
    let S := states M v
    obtain ⟨w, hw, one⟩ := finish M hs S
    have reset : ∃ q, ∀ p, M.evalFrom p (v ++ w) = q := by
      refine ⟨M.evalFrom M.start (v ++ w), fun p => ?_⟩
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
      exact one _ (mem_image_of_mem _ (mem_univ p)) _ (mem_image_of_mem _ (mem_univ M.start))
    have big := slow _ reset
    rw [List.length_append] at big
    have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
    apply Nat.le_of_mul_le_mul_right _ (pow_pos np 2)
    change n*n^2 ≤ 2*K*S.card*n^2
    change n^3 ≤ K*(v.length + w.length) at big
    change w.length ≤ S.card*n^2 at hw
    linarith only [short, big, (mul_le_mul_iff_right₀ (show 0 < K from hk)).mpr hw]
  · have h := best (u ++ v ++ w)
    simp only [cost, n, List.length_append] at h
    linarith only [h]

/-- Pushing forward the indicator function of S makes every positive weight t at least 1.
Applying gain t ≥ 2 − t at each such state gives a lower bound on the total gain. -/
theorem indicator_gain {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (S : Finset Q) (w : List α) :
    2 * ((run M S w).card : ℝ) - S.card ≤
      ∑ q, gain (push M w (fun z => if z ∈ S then 1 else 0) q) := by
  let Y : Q → ℝ := fun z => if z ∈ S then 1 else 0
  have pos (z : Q) : 0 ≤ Y z := by unfold Y; split <;> simp
  have point (q : Q) :
      2 * (if q ∈ run M S w then (1 : ℝ) else 0) - push M w Y q ≤
        gain (push M w Y q) := by
    have nn := push_nonneg M w pos q
    rw [gain, sub_le_sub_iff_right, le_div_iff₀ (by linarith)]
    split
    · rename_i h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      have b := push_ge M w pos z
      rw [show Y z = 1 by simp [Y, hz]] at b
      linarith
    · linarith
  have h := sum_le_sum (s := univ) (fun q _ => point q)
  rw [sum_sub_distrib, ← mul_sum, sum_push] at h
  simpa [Y] using h

/-- Constructs initial weights such that total gain plus a|w| is at least n/(2K) for every word w. -/
theorem hard_input {α Q : Type*} [Fintype Q] (M : DFA α Q) (hs : Sync M)
    (K : ℕ) (hk : 1 ≤ K)
    (slow : ∀ w : List α, (∃ q, ∀ p, M.evalFrom p w = q) → Fintype.card Q ^ 3 ≤ K * w.length)
    {a : ℝ} (ha : a * (Fintype.card Q : ℝ)^2 = 4*K) :
    ∃ Y : Q → ℝ, (∀ q, 0 ≤ Y q) ∧ (∀ q, Y q ≤ 1) ∧
      ∀ w, (Fintype.card Q : ℝ)/(2*K) ≤ payoff M a w Y := by
  obtain ⟨v, size, loss⟩ := hard M hs K hk slow
  let S := states M v
  refine ⟨fun z => if z ∈ S then 1 else 0, fun z => by by_cases hz : z ∈ S <;> simp [hz],
    fun z => by by_cases hz : z ∈ S <;> simp [hz], fun w => ?_⟩
  have kp : 0 < (K : ℝ) := by exact_mod_cast hk
  have np : 0 < (Fintype.card Q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨M.start⟩ : 0 < Fintype.card Q)
  have low : (Fintype.card Q : ℝ)/(2*K) ≤ S.card := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast size
  have h := loss [] w
  rw [List.nil_append, List.length_nil, zero_add, states, states, run_append] at h
  have hr : (Fintype.card Q : ℝ)^2 * S.card ≤
      (Fintype.card Q : ℝ)^2 * (run M S w).card + 2*K*w.length := by
    exact_mod_cast h
  have comp : (S.card : ℝ) ≤ 2 * ((run M S w).card : ℝ) - S.card + a*w.length := by
    apply (mul_le_mul_iff_right₀ (pow_pos np 2)).mp
    linarith only [hr, congrArg (fun c : ℝ => c*w.length) ha]
  exact low.trans (comp.trans (add_le_add_left (indicator_gain M S w) _))

end CernyProfile
