module

public import Cerny.Bottleneck
public import Cerny.SharpGap

/-!
# An Infinite Family Simultaneously Fixing Compression Gap and Minimum Rank

Let 2 ≤ k < n. Reaching rank k for the first time takes at least n−k steps.
Thereafter, each subsequent compression takes at least 2(n−k)+1 steps after the previous one.
A single reset word simultaneously achieves all of these lower bounds.
-/

@[expose] public section

namespace CernySharpGap

open Finset CernyRanks CernyReturn CernyBottleneck

section General

variable {n k d l : ℕ} {S : Finset (Fin n)} {a : Bool}

/-- Compression gap after reaching rank k. -/
def delay (n k : ℕ) := 2 * (n-k) + 1

/-- Tracks state positions d steps after the last compression. Producing two states at distance k
requires returning from the right endpoint once; afterward the smaller state moves left by at most 1 per step. -/
private def Timed (k d : ℕ) (S : Finset (Fin n)) : Prop :=
  Narrow k S ∧ (∀ x ∈ S, x.val + 1 ≤ k + d) ∧
  ∀ x ∈ S, ∀ y ∈ S, x.val = y.val + k → 2*(n-k) ≤ d + y.val

private theorem timed_start (hk : 2 ≤ k) (sub : S ⊆ band n 0 (k-1)) : Timed k 0 S := by
  refine ⟨fun x hx y hy => narrow_band n k x (sub hx) y (sub hy), fun x hx => ?_, ?_⟩
  · have := (mem_band.mp (sub hx)).2
    omega
  · intro x hx y _ h
    have := (mem_band.mp (sub hx)).2
    omega

variable (hk : 2 ≤ k) (hn : k < n)

private theorem timed_step (hs : Timed k d S) (a : Bool) :
    Timed k (d+1) (run (M hk hn) S [a]) := by
  refine ⟨narrow_step hk hn hs.1 a, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have := hs.2.1 p hp
    cases a <;> simp only [DFA.evalFrom_singleton, step_A, step_B] <;> split <;> omega
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    have b := hs.1 p hp q hq
    have c := hs.2.1 q hq
    have e := hs.2.2 p hp q hq
    cases a <;> simp only [DFA.evalFrom_singleton, step_A, step_B] <;> split_ifs <;> omega

private theorem paid (hs : Timed k d S) (hd : (run (M hk hn) S [a]).card < S.card) :
    delay n k ≤ d + 1 := by
  obtain ⟨_, h0, hK⟩ := (drop_iff hk hn hs.1 a).mp hd
  have h : 2*(n-k) ≤ d + 0 := hs.2.2 _ hK _ h0 (by simp)
  unfold delay
  simpa using Nat.succ_le_succ h

private def Stage (k d : ℕ) (S : Finset (Fin n)) : Prop :=
  Wide k S ∨ S.card ≤ k ∧ Timed k d S

private theorem stage_step (hs : Stage k d S) (a : Bool) :
    Stage k (if (run (M hk hn) S [a]).card < S.card then 0 else d+1) (run (M hk hn) S [a]) := by
  rcases hs with hw | ⟨hc, ht⟩
  · rcases wide_step hk hn hw a with wide | h
    · exact Or.inl wide
    · have := hw.card_gt
      rw [h, card_band (show k-1 < n by omega), ite_eq_left (by omega)]
      exact Or.inr ⟨by rw [card_band (by omega)]; omega, timed_start hk Subset.rfl⟩
  · refine Or.inr ⟨(run_le _ _ _).trans hc, ?_⟩
    split
    · rename_i h
      exact timed_start hk (drop_subset hk hn ht.1 h)
    · exact timed_step hk hn ht a

/-- For each state eliminated, count 1 down to k states and delay thereafter. -/
private def cost (n k c : ℕ) := (c-k) + min c k * delay n k

private theorem cost_step (hs : Stage k d S)
    (hd : (run (M hk hn) S [a]).card < S.card) :
    cost n k S.card ≤ d + 1 + cost n k (run (M hk hn) S [a]).card ∧
    cost n k S.card ≤ cost n k (run (M hk hn) S [a]).card + delay n k ∧
    (S.card ≤ k → delay n k ≤ d + 1) := by
  have eq := card_drop_le_one hk hn S a
  have e : S.card = (run (M hk hn) S [a]).card + 1 := by omega
  have per : 1 ≤ delay n k := by unfold delay; omega
  rcases hs with wide | ⟨hc, ht⟩
  · have := wide.card_gt
    have dc : cost n k S.card = cost n k (run (M hk hn) S [a]).card + 1 := by
      unfold cost
      rw [min_eq_right (by omega), min_eq_right (by omega)]
      omega
    omega
  · have charge := paid hk hn ht hd
    have dc : cost n k S.card = cost n k (run (M hk hn) S [a]).card + delay n k := by
      unfold cost
      rw [min_eq_left hc, min_eq_left (by omega), e, Nat.add_mul, one_mul]
      omega
    omega

/-- Derives a lower bound on the reset length from per-rank costs; for any word matching this
cost exactly, the maximum compression gap is at most delay. -/
private theorem account (hs : Stage k d S) (w : List Bool) :
    cost n k S.card ≤ d + w.length + cost n k (run (M hk hn) S w).card ∧
    cost n k S.card + gap (M hk hn) S d w ≤
      d + w.length + cost n k (run (M hk hn) S w).card + delay n k ∧
    ((run (M hk hn) S w).card < min S.card k → delay n k ≤ gap (M hk hn) S d w) := by
  induction w generalizing S d with
  | nil =>
    rw [run_nil, gap, List.length_nil]
    omega
  | cons a w ih =>
    have step := stage_step hk hn hs a
    rw [run_cons, gap, List.length_cons]
    by_cases hd : (run (M hk hn) S [a]).card < S.card
    · rw [ite_eq_left hd] at step ⊢
      have b := ih step
      obtain ⟨charge, unit, late⟩ := cost_step hk hn hs hd
      have one := card_drop_le_one hk hn S a
      omega
    · rw [ite_eq_right hd] at step ⊢
      have b := ih step
      have eq := run_le (M hk hn) S [a]
      have hcost := congrArg (cost n k) (le_antisymm eq (le_of_not_gt hd))
      omega

include hn in
private theorem initial : Stage k 0 (univ : Finset (Fin n)) := by
  exact Or.inl ⟨0, n-1, by omega, by omega, (band_full n).symm⟩

/-- One round trip maps [l,k−1] to [l+1,k−1], provided l < k−1. -/
def lap (n k : ℕ) := List.replicate (n-k) false ++ [false] ++ List.replicate (n-k) true

theorem length_lap : (lap n k).length = delay n k := by simp [lap, delay]; omega

theorem eval_lap (x : Fin n) (hx : x.val ≤ k-1) :
    ((M hk hn).evalFrom x (lap n k)).val = min (x.val + 1) (k-1) := by
  let y := (M hk hn).evalFrom x (List.replicate (n-k) false)
  have hy : y.val = x.val + (n-k) := eval_A hk hn x _ (by omega)
  let z := (M hk hn).step y false
  have hz : z.val = if y.val+1 < n then y.val+1 else n-k-1 := step_A hk hn y
  unfold lap
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
  change ((M hk hn).evalFrom z (List.replicate (n-k) true)).val = _
  split at hz
  · rw [eval_B hk hn z _ (by omega)]
    omega
  · have h : List.replicate (n-k) true = List.replicate z.val true ++ [true] := by
      rw [show n-k = z.val+1 by omega, List.replicate_succ']
    rw [h, DFA.evalFrom_of_append, DFA.evalFrom_singleton, step_B, eval_B hk hn _ _ le_rfl]
    split <;> omega

theorem run_lap (hl : l + 1 < k) :
    run (M hk hn) (band n l (k-1)) (lap n k) = band n (l+1) (k-1) := by
  ext y
  rw [run, mem_image, mem_band]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨lb, ub⟩ := mem_band.mp hx
    rw [eval_lap hk hn _ ub]
    omega
  · intro hy
    let x : Fin n := ⟨y.val-1, by omega⟩
    have hx : x.val = y.val-1 := rfl
    refine ⟨x, mem_band.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [eval_lap hk hn x (by omega)]
    omega

/-- Moving left n−k times at the start eliminates exactly one state per step. -/
theorem start_left {r : ℕ} (hr' : r < n) (p : ℕ) (hp : p ≤ r + 1 - k) :
    run (M hk hn) (band n 0 r) (List.replicate p true) = band n 0 (r-p) ∧
    gap (M hk hn) (band n 0 r) 0 (List.replicate p true) ≤ 1 := by
  induction p generalizing r with
  | zero => simp [run_nil, gap]
  | succ p ih =>
    have e := run_band_B hk hn (l := 0) (r := r) (by omega) hr'
    have less : (band n 0 (r-1)).card < (band n 0 r).card := by
      rw [card_band (by omega), card_band hr']
      omega
    obtain ⟨step, small⟩ := ih (r := r-1) (by omega) (by omega)
    rw [List.replicate_succ, run_cons, gap, e, Nat.zero_sub, ite_eq_left less, step,
      show r-1-p = r-(p+1) by omega]
    exact ⟨rfl, max_le le_rfl small⟩

theorem opening :
    states (M hk hn) (List.replicate (n-k) true) = band n 0 (k-1) ∧
    gap (M hk hn) univ 0 (List.replicate (n-k) true) ≤ 1 := by
  have h := start_left hk hn (r := n-1) (by omega) (n-k) (by omega)
  rw [band_full, show n-1-(n-k) = k-1 by omega] at h
  exact h

/-- Performs the initial n−k steps followed by j fixed round trips. -/
def route (n k : ℕ) : ℕ → List Bool
  | 0 => List.replicate (n-k) true
  | j+1 => route n k j ++ lap n k

theorem length_route (j : ℕ) : (route n k j).length = n-k + j * delay n k := by
  induction j with
  | zero => simp [route]
  | succ j ih => rw [route, List.length_append, ih, length_lap, Nat.succ_mul, add_assoc]

theorem route_image {j : ℕ} (hj : j < k) :
    states (M hk hn) (route n k j) = band n j (k-1) := by
  induction j with
  | zero => exact (opening hk hn).1
  | succ j ih =>
    rw [route, states, run_append, ← states, ih (by omega), run_lap hk hn hj]

theorem route_resets : ∃ q, ∀ p, (M hk hn).evalFrom p (route n k (k-1)) = q := by
  apply (rank_one _ _).mp
  rw [route_image hk hn (by omega), card_band (by omega)]
  omega

theorem sync : Sync (M hk hn) := ⟨_, route_resets hk hn⟩

/-- Any word reducing the rank below k has a compression gap at least as long as one round trip. -/
theorem long_gap {w : List Bool} (h : (states (M hk hn) w).card < k) :
    delay n k ≤ gap (M hk hn) univ 0 w := by
  apply (account hk hn (initial hn) w).2.2
  rw [card_univ, Fintype.card_fin, min_eq_right hn.le]
  exact h

theorem reset_cost {w : List Bool} (reset : ∃ q, ∀ p, (M hk hn).evalFrom p w = q) :
    n-k + (k-1) * delay n k ≤ w.length ∧
      n-k + (k-1) * delay n k + gap (M hk hn) univ 0 w ≤ w.length + delay n k := by
  have h := account hk hn (initial hn) w
  have eq := (rank_one (M hk hn) w).mpr reset
  unfold states at eq
  rw [card_univ, Fintype.card_fin, eq] at h
  have c : cost n k n = n-k + (k-1) * delay n k + delay n k := by
    unfold cost
    rw [min_eq_right hn.le, add_assoc, ← Nat.succ_mul, show (k-1).succ = k by omega]
  have c1 : cost n k 1 = delay n k := by
    unfold cost
    rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega), one_mul, zero_add]
  rw [c, c1] at h
  omega

/-- The same word achieves both the reset threshold and the minimum possible maximum compression gap. -/
theorem optimal :
    let w := route n k (k-1)
    (∃ q, ∀ p, (M hk hn).evalFrom p w = q) ∧
      w.length = n-k + (k-1) * delay n k ∧ gap (M hk hn) univ 0 w = delay n k ∧
      ∀ v : List Bool, (∃ q, ∀ p, (M hk hn).evalFrom p v = q) → w.length ≤ v.length := by
  have ok := route_resets hk hn
  have e := length_route (n := n) (k := k) (k-1)
  have up := (reset_cost hk hn ok).2
  have low := long_gap hk hn (((rank_one _ _).mpr ok).trans_lt (by omega))
  exact ⟨ok, e, by omega, fun v hv => e.le.trans (reset_cost hk hn hv).1⟩

theorem bottleneck : B (M hk hn) (sync hk hn) = 2*(n-k)+1 := by
  let N := M hk hn
  let b := B N (sync hk hn)
  have h := optimal hk hn
  refine le_antisymm ((B_le_iff _ _ _).mpr ⟨_, h.1, h.2.2.1.le⟩) ?_
  obtain ⟨w, reset, bound⟩ := (B_le_iff N (sync hk hn) b).mp le_rfl
  have eq := (rank_one N _).mpr reset
  exact (long_gap hk hn (eq.trans_lt (by omega))).trans bound

/-- Increasing t by a single step drops the minimum rank from k to 1. -/
theorem min_rank (t : ℕ) (ht : 1 ≤ t) :
    m (M hk hn) t = if t ≤ 2*(n-k) then k else 1 := by
  split
  · rename_i upper
    have h := opening hk hn
    refine le_antisymm ((m_le _ (h.2.trans ht)).trans ?_) ?_
    · rw [h.1, card_band (by omega)]
      omega
    · obtain ⟨w, eq, ok⟩ := attain (M hk hn) t
      by_contra! lt
      have lower := long_gap hk hn (eq.trans_lt lt)
      unfold delay at lower
      omega
  · rename_i h
    apply (B_le_iff_m _ (sync hk hn) _).mp
    rw [bottleneck]
    omega

end General

theorem half {n : ℕ} (hn : 4 ≤ n) :
    m (M (k := n/2) (by omega) (by omega : n/2 < n)) n = n/2 := by
  rw [min_rank _ _ _ (by omega), ite_eq_left (by omega)]

theorem sharp {n : ℕ} (hn : 3 ≤ n) :
    B (M (n := n) (k := 2) le_rfl (by omega)) (sync le_rfl (by omega)) = 2*n-3 := by
  rw [bottleneck]
  omega

end CernySharpGap
