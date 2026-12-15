module

public import Cerny.Profile
import Cerny.Saddle
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Maximizing Minimum Gain Over Words

Assign nonnegative weights x to the states and define each word's gain from the preimage weights.
Choose weights maximizing the minimum gain over all words. For any perturbation direction of the
weights, some minimizing word has nonpositive directional derivative in that direction.
The minimax theorem then yields a single probability distribution valid for all directions.
-/

namespace CernyProfile

open Finset Filter Topology
open scoped Classical

noncomputable section

variable {α Q : Type*} [Fintype Q] (M : DFA α Q)

private def box (Q : Type*) [Fintype Q] : Set (Q → ℝ) :=
  Set.Icc 0 (fun _ => 4 * (Fintype.card Q : ℝ) + 1)

private lemma payoff_continuous (a : ℝ) (w : List α) :
    ContinuousOn (payoff M a w) (box Q) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hp (q : Q) : 1 + push M w x q ≠ 0 := by
    have := push_nonneg M w hx.1 q
    linarith
  have hc (q : Q) : ContinuousAt (fun y => push M w y q) x := by
    unfold push
    fun_prop
  unfold payoff gain
  fun_prop (disch := exact hp _)

private theorem peak {a : ℝ} (ha : 0 < a)
    {L : ℝ} (Y : Q → ℝ) (hY : ∀ q, 0 ≤ Y q) (hY' : ∀ q, Y q ≤ 1)
    (low : ∀ w, L ≤ payoff M a w Y) :
    ∃ (x : Q → ℝ) (m : ℝ) (W : Finset (List α)),
      x ∈ box Q ∧ L ≤ m ∧ (∀ w, m ≤ payoff M a w x) ∧
      ∀ y ∈ box Q, ∃ w ∈ W, payoff M a w y ≤ m := by
  obtain ⟨W, hW, hw⟩ := representatives M
  let F (x : Q → ℝ) := W.inf' hW fun w => payoff M a w x
  have cF : ContinuousOn F (box Q) :=
    ContinuousOn.finset_inf'_apply (f := payoff M a) hW fun w _ => payoff_continuous M a w
  have Ymem : Y ∈ box Q := by
    exact ⟨hY, fun q => (hY' q).trans (by change (1 : ℝ) ≤ 4 * (Fintype.card Q : ℝ) + 1; simp)⟩
  have k : IsCompact (box Q) := isCompact_Icc
  obtain ⟨x, hx, fm⟩ := k.exists_isMaxOn ⟨Y, Ymem⟩ cF
  refine ⟨x, F x, W, hx, ?_, ?_, ?_⟩
  · obtain ⟨w, _, eq⟩ := exists_mem_eq_inf' hW (fun w => payoff M a w Y)
    exact (low w).trans (eq.ge.trans (fm Ymem))
  · intro u
    obtain ⟨v, hv, hlen, same⟩ := hw u
    have he : push M v x = push M u x := by
      funext q
      simp only [push, fiber, same]
    apply (inf'_le (fun w => payoff M a w x) hv).trans
    unfold payoff
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha.le)
  · intro y hy
    obtain ⟨w, hw', eq⟩ := exists_mem_eq_inf' hW (fun w => payoff M a w y)
    exact ⟨w, hw', eq.ge.trans (fm hy)⟩

private def towards (x y : Q → ℝ) (t : ℝ) := fun q => x q + t * (y q - x q)

omit [Fintype Q] in
private lemma towards_zero (x y : Q → ℝ) : towards x y 0 = x := by
  funext q
  simp [towards]

private lemma towards_mem {x y : Q → ℝ} (hx : x ∈ box Q) (hy : y ∈ box Q)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : towards x y t ∈ box Q := by
  let B := 4 * (Fintype.card Q : ℝ) + 1
  have move (q : Q) : towards x y t q = (1-t)*x q + t*y q := by unfold towards; ring
  have lo : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  constructor
  · intro q
    rw [move]
    exact add_nonneg (mul_nonneg lo (hx.1 q)) (mul_nonneg ht.1.le (hy.1 q))
  · intro q
    rw [move]
    refine (add_le_add (mul_le_mul_of_nonneg_left (show x q ≤ B from hx.2 q) lo)
      (mul_le_mul_of_nonneg_left (show y q ≤ B from hy.2 q) ht.1.le)).trans ?_
    change (1-t)*B + t*B ≤ B
    linarith

private def secant (w : List α) (x y : Q → ℝ) (t : ℝ) :=
  ∑ q, (push M w y q - push M w x q) *
    (4 / ((1 + push M w x q) * (1 + push M w (towards x y t) q)) - 1)

private lemma secant_zero (w : List α) (x y : Q → ℝ) :
    secant M w x y 0 =
      ∑ q, (y q - x q) * slope (push M w x (M.evalFrom q w)) := by
  have h := pair_push M w (fun q => y q - x q) (fun q => slope (push M w x q))
  simp only [push_sub] at h
  simpa only [secant, towards_zero, slope, sq] using h

private lemma secant_continuous (w : List α) {x : Q → ℝ} (hx : x ∈ box Q) (y : Q → ℝ) :
    ContinuousAt (secant M w x y) 0 := by
  have hp (q : Q) : (1 + push M w x q) * (1 + push M w (towards x y 0) q) ≠ 0 := by
    have hn : 0 ≤ push M w x q := push_nonneg M w hx.1 q
    rw [towards_zero]
    positivity
  have hc (q : Q) : ContinuousAt (fun t => push M w (towards x y t) q) 0 := by
    unfold push towards
    fun_prop
  unfold secant
  fun_prop (disch := exact hp _)

private lemma secant_incr (a : ℝ) (w : List α) {x y : Q → ℝ}
    (hx : x ∈ box Q) (hy : y ∈ box Q) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    payoff M a w (towards x y t) - payoff M a w x = t * secant M w x y t := by
  have hz := towards_mem hx hy ht
  unfold payoff secant
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [gain_sub (push_nonneg M w hx.1 q) (push_nonneg M w hz.1 q)]
  unfold towards
  rw [push_mix]
  ring

/-- If the directional derivative is positive for every minimizing word, a small step raises the minimum gain. -/
private lemma direction (a : ℝ) (W : Finset (List α)) {x : Q → ℝ} (hx : x ∈ box Q)
    {m : ℝ} (lower : ∀ w, m ≤ payoff M a w x)
    (upper : ∀ z ∈ box Q, ∃ w ∈ W, payoff M a w z ≤ m)
    (y : Q → ℝ) (hy : y ∈ box Q) :
    ∃ w ∈ W, payoff M a w x = m ∧
      ∑ q, (y q - x q) * slope (push M w x (M.evalFrom q w)) ≤ 0 := by
  by_contra! h
  have localInc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w ∈ W,
      m < payoff M a w x + t * secant M w x y t := by
    rw [W.eventually_all]
    intro w hw
    have hc := secant_continuous M w hx y
    rcases (lower w).eq_or_lt with eq | lt
    · have pos : 0 < secant M w x y 0 := by
        rw [secant_zero]
        exact h w hw eq.symm
      have hp := (hc.tendsto.eventually (eventually_gt_nhds pos)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [hp, self_mem_nhdsWithin] with t ht ht'
      exact eq.trans_lt (lt_add_of_pos_right _ (mul_pos ht' ht))
    · have hc' : ContinuousAt (fun t => payoff M a w x + t * secant M w x y t) 0 :=
        continuousAt_const.add (continuousAt_id.mul hc)
      exact (hc'.tendsto.eventually (eventually_gt_nhds (show
        m < payoff M a w x + (0 : ℝ) * secant M w x y 0 by simpa using lt))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t, ht, inc⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).and localInc).exists
  obtain ⟨w, hw, hw'⟩ := upper (towards x y t) (towards_mem hx hy ht)
  linarith [secant_incr M a w hx hy ht, inc w hw]

private theorem stationary (a : ℝ) (W : Finset (List α)) {x : Q → ℝ} (hx : x ∈ box Q)
    {m : ℝ} (lower : ∀ w, m ≤ payoff M a w x)
    (upper : ∀ z ∈ box Q, ∃ w ∈ W, payoff M a w z ≤ m) :
    ∃ (A : Finset (List α)) (p : List α → ℝ),
      (∀ w ∈ A, payoff M a w x = m) ∧ (∀ w ∈ A, 0 ≤ p w) ∧
      (∑ w ∈ A, p w) = 1 ∧
      ∀ y ∈ box Q, ∑ w ∈ A, p w *
        (∑ q, (y q - x q) * slope (push M w x (M.evalFrom q w))) ≤ 0 := by
  let A := W.filter (fun w => payoff M a w x = m)
  let g (i : A) (q : Q) := slope (push M i.val x (M.evalFrom q i.val))
  have each (y : Q → ℝ) (hy : y ∈ box Q) :
      ∃ i : A, ∑ q, (y q - x q) * g i q ≤ 0 := by
    obtain ⟨w, hw, eq, le⟩ := direction M a W hx lower upper y hy
    exact ⟨⟨w, mem_filter.mpr ⟨hw, eq⟩⟩, le⟩
  let _ : Nonempty A := (each x hx).nonempty
  have hp : 0 < 4 * (Fintype.card Q : ℝ) + 1 := by positivity
  obtain ⟨r, hr, ht, hs⟩ := CernySaddle.mix g x hp (fun y hy hy' => each y ⟨hy, hy'⟩)
  let p (w : List α) := if h : w ∈ A then r ⟨w, h⟩ else 0
  have he (i : A) : p i.val = r i := by simp [p, i.property]
  refine ⟨A, p, fun _ hw => (mem_filter.mp hw).2, ?_, ?_, ?_⟩
  · intro w hw
    rw [show p w = r ⟨w, hw⟩ from he ⟨w, hw⟩]
    exact hr _
  · rw [sum_subtype A (fun _ => Iff.rfl)]
    simpa only [he] using ht
  · intro y hy
    rw [sum_subtype A (fun _ => Iff.rfl)]
    simpa only [he, g] using hs y hy.1 hy.2

/-- Increasing a single coordinate shows its mean slope is nonpositive.
Scaling all coordinates toward 0 shows the inner product of the slope with the weights is 0. -/
private lemma zero_mean {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q)
    (xs : ∑ q, x q ≤ 4 * (Fintype.card Q : ℝ)) (A : Finset (List α)) (p : List α → ℝ)
    (hs : ∀ y ∈ box Q, ∑ w ∈ A, p w *
      (∑ q, (y q - x q) * slope (push M w x (M.evalFrom q w))) ≤ 0) :
    (∀ q, ∑ w ∈ A, p w * slope (push M w x (M.evalFrom q w)) ≤ 0) ∧
      ∑ w ∈ A, p w * (∑ q, push M w x q * slope (push M w x q)) = 0 := by
  have unit (q : Q) : ∑ w ∈ A, p w * slope (push M w x (M.evalFrom q w)) ≤ 0 := by
    let y (z : Q) := x z + if z = q then 1 else 0
    have hy : y ∈ box Q := by
      constructor
      · intro z
        exact add_nonneg (hx z) (by split <;> norm_num)
      · intro z
        have le : x z ≤ ∑ i, x i := single_le_sum (fun i _ => hx i) (mem_univ z)
        exact add_le_add (le.trans xs) (by split <;> norm_num)
    simpa [y, ite_mul] using hs y hy
  refine ⟨unit, ?_⟩
  simp_rw [pair_push]
  apply le_antisymm
  · simp_rw [mul_sum, mul_left_comm (p _) (x _)]
    rw [sum_comm]
    exact sum_nonpos fun q _ => by rw [← mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos (hx q) (unit q)
  · have h0 : (0 : Q → ℝ) ∈ box Q := by
      refine ⟨le_rfl, fun _ => ?_⟩
      change (0 : ℝ) ≤ 4 * (Fintype.card Q : ℝ) + 1
      positivity
    simpa only [Pi.zero_apply, zero_sub, neg_mul, sum_neg_distrib, mul_neg,
      neg_nonpos] using hs 0 h0

/-- When w achieves the minimum gain, the decrease from prepending u is bounded by
the cost of u, written including the difference from the tangent. -/
private lemma prefix_budget {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q)
    (a : ℝ) (u w : List α) (hw : payoff M a w x ≤ payoff M a (u ++ w) x) :
    (∑ q, gap (push M w x q) (push M w (push M u x) q)) -
      (∑ q, push M u x q * slope (push M w x (M.evalFrom q w))) +
      (∑ q, push M w x q * slope (push M w x q)) ≤ a * u.length := by
  rw [← pair_push M w (push M u x) (fun z => slope (push M w x z)),
    ← sum_sub_distrib, ← sum_add_distrib]
  have eq (q : Q) :
      gap (push M w x q) (push M w (push M u x) q) -
          push M w (push M u x) q * slope (push M w x q) +
          push M w x q * slope (push M w x q) =
        gain (push M w x q) - gain (push M w (push M u x) q) := by
    rw [← neg_sub (gain (push M w (push M u x) q)) (gain (push M w x q)),
      tangent (push_nonneg M w hx q) (push_nonneg M w (push_nonneg M u hx) q)]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib]
  simp only [payoff, push_append, List.length_append, Nat.cast_add, mul_add] at hw
  linarith

/-- Suppose that for some initial configuration Y, every word has gain at least L.
Then there exist weights with total sum at least L/3 and a word distribution satisfying the dual condition. -/
public theorem dual {a : ℝ} (ha : 0 < a) {L : ℝ} (hl : 0 ≤ L)
    (Y : Q → ℝ) (hY : ∀ q, 0 ≤ Y q) (hY' : ∀ q, Y q ≤ 1)
    (low : ∀ w, L ≤ payoff M a w Y) :
    ∃ x W p, Dual M a x W p ∧ L ≤ 3 * ∑ q, x q := by
  obtain ⟨x, m, W, hx, hm, lower, upper⟩ := peak M ha Y hY hY' low
  have hx0 : ∀ q, 0 ≤ x q := hx.1
  have base := hm.trans (lower [])
  obtain ⟨mass, size⟩ := payoff_bounds M hx0 a
  have xs : ∑ q, x q ≤ 4 * (Fintype.card Q : ℝ) := by linarith
  obtain ⟨A, p, active, hp, ht, hs⟩ := stationary M a W hx lower upper
  obtain ⟨unit, tight⟩ := zero_mean M hx0 xs A p hs
  refine ⟨x, A, p, ⟨hx0, xs, hp, ht, unit, tight, ?_⟩, base.trans mass⟩
  intro u
  have bound (w : List α) (hw : w ∈ A) :=
    mul_le_mul_of_nonneg_left
      (prefix_budget M hx0 a u w ((active w hw).le.trans (lower _))) (hp w hw)
  have tot := sum_le_sum bound
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, tight, add_zero,
    ← sum_mul, ht, one_mul] at tot
  exact tot

end

end CernyProfile
