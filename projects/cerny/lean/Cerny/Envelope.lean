module

public import Cerny.Arrival
public import Cerny.Rates
public import Cerny.SamplingScale
public import Cerny.Greedy

/-!
# From the merge graph to stage costs

Gives an upper bound on s for a set that does not merge by the left endpoint s of the interval.
While the set is large, the small maximum degree also allows applying the sampling inequality.
-/

@[expose] public section

namespace CernyEnvelope

open Finset CernyReturn CernyRanks CernyIntervals CernyDegree CernyTransport
open CernyThreshold CernyArrival CernyBlockTransport CernySamplingScale
open CernyRates CernyGreedy CernyPotential

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g : List α}
variable {s t u d L J K : ℕ}

theorem count (st : Stable M v (2*K+2) (divisions K) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d)
    {x y : X} (apart : ¬ Merges M L (ι x) (ι y)) :
    2*s ≤ edgeBound (Fintype.card Q) (Fintype.card X) d
      (2*(Fintype.card Q / divisions K)) (Fintype.card Q / divisions K) ∧
    2*s ≤ CernyBlockRefinement.refined (Fintype.card Q) (Fintype.card X) d
      (2*(Fintype.card Q / divisions K)) (Fintype.card Q / divisions K) := by
  have hst := cal.start
  have low := cal.last
  have inside := cal.inside
  have ne : ¬ Merges M t (ι x) (ι y) := fun h => apart (h.mono (by omega))
  have rank (w : List α) (hw : w.length < Fintype.card Q) :
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ w ++ v)).card +
        Fintype.card Q / divisions K := by
    rw [List.append_assoc]
    apply st.core_rank p
    rw [List.length_append]
    exact (Nat.add_le_add_right hw.le _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have high (z : X) : (graph M ι (t + Fintype.card Q) z).card ≤
      d + 2 * (Fintype.card Q / divisions K) :=
    (card_le_card (graph_mono low)).trans (cal.high z)
  have le := Nat.mul_le_mul_left 2 (show s ≤ t by omega)
  exact ⟨le.trans (time_le M ι v π p.factor p.onto sc hsync ne (s := s)
    (by omega) rank cal.low high), le.trans (CernyBlockRefinement.time_le M ι v π
    p.factor p.onto sc hsync ne (s := s) (by omega) rank cal.low high)⟩

private theorem below_size {n m k : ℕ} (hm : 1 < m) (big : 2*n ≤ m * J)
    (j : 0 < J) (hk : 20*J ≤ K) (size : k*K ≤ 12*n) :
    k+1 < m := by
  have h := (Nat.mul_le_mul_left k hk).trans size
  have l : 20*k ≤ 6*m := by
    apply Nat.le_of_mul_le_mul_right _ j
    nlinarith only [big, h]
  omega

/-- Bounds the time that can elapse while the degree stays small in terms of the rank already achieved. -/
theorem before (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (p : Core M ι π v) (hsync : Sync M) (hv : v.length ≤ Fintype.card Q ^ 2)
    (best : Minimum M (2 * Fintype.card Q ^ 2) g)
    (cal : Calm M ι v (2*(J^8)+2) (divisions (J^8)) L s t u d)
    (hm : 1 < Fintype.card X) (big : 2 * Fintype.card Q ≤ Fintype.card X * J)
    (hd : d * J^8 ≤ 10 * Fintype.card Q) :
    (s : ℚ) / (Fintype.card Q : ℚ)^2 ≤
      (defect (Fintype.card Q) (states M g).card)^2/2 + 8/(J : ℚ) := by
  let n := Fintype.card Q
  let k := d + 2*(n / divisions (J^8))
  have hsize : k*J^8 ≤ 12*n := by
    unfold k
    nlinarith only [hd, error_le (J^8) n, show n = Fintype.card Q by rfl]
  have few : k+1 < Fintype.card X := below_size hm big (by omega) (switching hj) hsize
  have up (x : X) : (graph M ι s x).card ≤ k := by
    have le : s ≤ u := by have := cal.width; omega
    exact (card_le_card (graph_mono le)).trans (cal.high x)
  obtain ⟨l, late, last, sample⟩ := arrival p hsync hv best up few
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr late.le) (by positivity)).trans
    (sample_bound hj hn last (Nat.sub_le _ _) hsize sample)

/-- If no two states merge within length L, then the time s chosen near L is
at most the price function value plus an error term 8/J. -/
theorem estimate (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(J^8)+2) (divisions (J^8)) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (hv : v.length ≤ Fintype.card Q ^ 2) (best : Minimum M (2 * Fintype.card Q ^ 2) g)
    (cal : Calm M ι v (2*(J^8)+2) (divisions (J^8)) L s t u d)
    (S : Finset X) (hs : 1 < S.card) (big : 2 * Fintype.card Q ≤ S.card * J)
    (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
    (s : ℚ) / (Fintype.card Q : ℚ)^2 ≤
      price (defect (Fintype.card Q) (states M g).card)
        (defect (Fintype.card Q) (Fintype.card X)) (1/(J:ℚ))
        (defect (Fintype.card Q) S.card) + 8/(J : ℚ) := by
  have j : 0 < J := by omega
  have k := switching hj
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have mn := Fintype.card_le_of_surjective _ p.onto
  have sm := card_le_univ S
  have sn := sm.trans mn
  have size : Fintype.card Q ≤ S.card * J^8 :=
    (show Fintype.card Q ≤ S.card * J by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have gap := disparity (by omega) st p sc hsync cal S size indep
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
  obtain ⟨cnt,refined⟩ := count st p sc hsync cal (indep x hx y hy ne)
  unfold price
  split
  next h =>
    have hd := small_degree np mn sn j k gap h
    have head := head_count np mn j k cnt hd
    have extra := before hj hn p hsync hv best cal (by omega)
      (big.trans (Nat.mul_le_mul_right J sm)) hd
    rw [early, ← min_add_add_right, le_min_iff]
    refine ⟨?_, extra⟩
    have corr : (4 : ℚ)/J ≤ 8/J := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact head.trans (add_le_add le_rfl corr)
  next h =>
    have hd := large_degree np mn sn j k gap (not_lt.mp h)
    have tail := tail_count np mn j k cnt refined hd
    exact tail.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

end CernyEnvelope
