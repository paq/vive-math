module

public import Cerny.Ranks

/-!
# Minimum rank reachable under bounded compression gaps

Let i₁ < … < iₖ be the positions where the image of the full state set
strictly shrinks, with i₀ = 0. Let B be the minimum over all reset words
of the maximum compression gap iⱼ − iⱼ₋₁. We study its relation to the
minimum rank m(t) reachable when gaps are restricted to at most t.
-/

@[expose] public section

namespace CernyBottleneck

open Finset CernyRanks CernyReturn CernyThreshold
open scoped Classical

variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

/-- d is the number of steps since the previous compression; trailing letters
after the last compression are ignored. If no compression occurs, the maximum is 0. -/
def gap (S : Finset Q) (d : ℕ) : List α → ℕ
  | [] => 0
  | a :: v =>
    let T := run M S [a]
    if T.card < S.card then max (d + 1) (gap T 0 v) else gap T (d + 1) v

theorem run_nil (S : Finset Q) : run M S [] = S := by simp [run]

theorem run_cons (S : Finset Q) (a : α) (v : List α) :
    run M S (a :: v) = run M (run M S [a]) v :=
  run_append M S [a] v

theorem gap_le (S : Finset Q) (d : ℕ) (w : List α) : gap M S d w ≤ d + w.length := by
  induction w generalizing S d with
  | nil => simp [gap]
  | cons a w ih =>
    rw [gap, List.length_cons]
    split
    · have := ih (run M S [a]) 0
      omega
    · have := ih (run M S [a]) (d+1)
      omega

/-- Drop letters after the last compression while achieving the same rank.
Any word of length at most t can then be appended without violating the gap bound. -/
private theorem trim {S : Finset Q} {d t : ℕ} {w : List α} (bound : gap M S d w ≤ t)
    (drops : (run M S w).card < S.card) :
    ∃ u : List α, (run M S u).card = (run M S w).card ∧
      d + u.length ≤ (S.card - (run M S w).card) * t ∧
      ∀ v : List α, v.length ≤ t → gap M S d (u ++ v) ≤ t := by
  induction w generalizing S d with
  | nil => simp [run_nil] at drops
  | cons a w ih =>
    let T := run M S [a]
    rw [run_cons] at drops ⊢
    change (run M T w).card < S.card at drops
    rw [gap] at bound
    by_cases h : T.card < S.card
    · have split : d + 1 ≤ t ∧ gap M T 0 w ≤ t := by
        simpa only [show (run M S [a]).card < S.card from h, ite_true, max_le_iff] using bound
      have tail : ∃ u : List α, (run M T u).card = (run M T w).card ∧
          u.length ≤ (T.card - (run M T w).card) * t ∧
          ∀ v : List α, v.length ≤ t → gap M T 0 (u ++ v) ≤ t := by
        rcases (run_le M T w).eq_or_lt with he | hl
        · refine ⟨[], by rw [run_nil, he], Nat.zero_le _, ?_⟩
          intro v hv
          simpa using (gap_le M T 0 v).trans (by simpa using hv : 0 + v.length ≤ t)
        · simpa only [zero_add] using ih split.2 hl
      obtain ⟨u, eq, len, ok⟩ := tail
      refine ⟨a :: u, by rw [run_cons]; exact eq, ?_, ?_⟩
      · have ne := run_le M T w
        have loss := Nat.mul_le_mul_right t
          (show T.card - (run M T w).card + 1 ≤ S.card - (run M T w).card by omega)
        rw [Nat.add_mul, one_mul] at loss
        rw [List.length_cons]
        change d + (u.length + 1) ≤ (S.card - (run M T w).card) * t
        omega
      · intro v hv
        rw [List.cons_append, gap]
        exact (ite_eq_left (show (run M S [a]).card < S.card from h)).le.trans
          (max_le split.1 (ok _ hv))
    · have he : T.card = S.card := le_antisymm (run_le M _ _) (le_of_not_gt h)
      have cost : gap M T (d+1) w ≤ t := by
        simpa only [show ¬ (run M S [a]).card < S.card from h, ite_false] using bound
      obtain ⟨u, eq, len, ok⟩ := ih cost (by omega)
      refine ⟨a :: u, by rw [run_cons]; exact eq, ?_, ?_⟩
      · rw [List.length_cons]
        rw [he] at len
        change d + (u.length + 1) ≤ (S.card - (run M T w).card) * t
        omega
      · intro v hv
        rw [List.cons_append, gap]
        exact (ite_eq_right (show ¬ (run M S [a]).card < S.card from h)).le.trans (ok _ hv)

theorem shorten {S : Finset Q} {t : ℕ} {w : List α} (bound : gap M S 0 w ≤ t) :
    ∃ u : List α, (run M S u).card = (run M S w).card ∧
      u.length ≤ (S.card - (run M S w).card) * t ∧
      ∀ v : List α, v.length ≤ t → gap M S 0 (u ++ v) ≤ t := by
  rcases (run_le M S w).eq_or_lt with he | hl
  · refine ⟨[], by rw [run_nil, he], Nat.zero_le _, ?_⟩
    intro v hv
    simpa using (gap_le M S 0 v).trans (by simpa using hv : 0 + v.length ≤ t)
  · simpa only [zero_add] using trim M bound hl

variable [Fintype Q]

/-- Letters before the first drop in the image size of the full state set may be omitted. -/
private theorem first {d t : ℕ} {w : List α} (bound : gap M univ d w ≤ t)
    (drops : (states M w).card < Fintype.card Q) :
    ∃ (a : α) (v : List α), (states M [a]).card < Fintype.card Q ∧
      gap M (states M [a]) 0 v ≤ t ∧ states M (a :: v) = states M w ∧ 1 ≤ t := by
  induction w generalizing d with
  | nil => simp [states, run_nil] at drops
  | cons a w ih =>
    rw [gap] at bound
    by_cases h : (run M univ [a]).card < (univ : Finset Q).card
    · rw [ite_eq_left h] at bound
      exact ⟨a, w, by rw [card_univ] at h; exact h, (max_le_iff.mp bound).2,
        rfl, le_trans (Nat.le_add_left 1 d) (max_le_iff.mp bound).1⟩
    · have same : run M univ [a] = univ :=
        eq_of_subset_of_card_le (subset_univ _) (le_of_not_gt h)
      rw [ite_eq_right h, same] at bound
      have eq : states M (a :: w) = states M w := by unfold states; rw [run_cons, same]
      rw [eq] at drops ⊢
      exact ih bound drops

/-- Reaching rank r < n from the full state set requires length at most 1 + (n−r−1)t. -/
theorem reach_rank {w : List α} {t : ℕ} (bound : gap M univ 0 w ≤ t)
    (drops : (states M w).card < Fintype.card Q) :
    ∃ u : List α, (states M u).card = (states M w).card ∧
      u.length ≤ 1 + (Fintype.card Q - (states M w).card - 1) * t ∧
      ∀ v : List α, v.length ≤ t → gap M univ 0 (u ++ v) ≤ t := by
  obtain ⟨a, v, ha, hv, eq, ht⟩ := first M bound drops
  obtain ⟨u, eu, len, ok⟩ := shorten M hv
  have start (s : List α) : states M (a :: s) = run M (states M [a]) s :=
    run_cons M univ a s
  rw [start] at eq
  rw [eq] at eu len
  refine ⟨a :: u, (congrArg Finset.card (start _)).trans eu, ?_, ?_⟩
  · rw [List.length_cons, add_comm u.length]
    exact Nat.add_le_add_left (len.trans (Nat.mul_le_mul_right t (by omega))) _
  · intro x hx
    rw [List.cons_append, gap, ite_eq_left (show (run M univ [a]).card < (univ : Finset Q).card by
      rw [card_univ]; exact ha)]
    exact max_le ht (ok x hx)

theorem rank_possible (t : ℕ) :
    ∃ r : ℕ, ∃ w : List α, (states M w).card = r ∧ gap M univ 0 w ≤ t :=
  ⟨_, [], rfl, Nat.zero_le _⟩

/-- Minimum rank reachable with compression gaps bounded by t. -/
noncomputable def m (t : ℕ) : ℕ := Nat.find (rank_possible M t)

theorem attain (t : ℕ) :
    ∃ w : List α, (states M w).card = m M t ∧ gap M univ 0 w ≤ t :=
  Nat.find_spec (rank_possible M t)

theorem m_le {w : List α} {t : ℕ} (bound : gap M univ 0 w ≤ t) : m M t ≤ (states M w).card :=
  Nat.find_min' (rank_possible M t) ⟨w, rfl, bound⟩

theorem m_pos (t : ℕ) : 1 ≤ m M t := by
  obtain ⟨w, eq, _⟩ := attain M t
  rw [← eq]
  exact card_pos.mpr (states_nonempty M w)

theorem m_antitone : Antitone (m M) := by
  intro t t' h
  obtain ⟨w, eq, bound⟩ := attain M t
  exact (m_le M (bound.trans h)).trans eq.le

theorem gap_possible (hs : Sync M) :
    ∃ t, ∃ w : List α, (∃ q, ∀ p, M.evalFrom p w = q) ∧ gap M univ 0 w ≤ t := by
  obtain ⟨w, h⟩ := hs
  exact ⟨_, w, h, le_rfl⟩

/-- Minimum over all reset words of the maximum compression gap. -/
noncomputable def B (hs : Sync M) : ℕ := Nat.find (gap_possible M hs)

theorem B_le_iff (hs : Sync M) (t : ℕ) :
    B M hs ≤ t ↔ ∃ w : List α, (∃ q, ∀ p, M.evalFrom p w = q) ∧ gap M univ 0 w ≤ t := by
  constructor
  · intro h
    obtain ⟨w, reset, bound⟩ := Nat.find_spec (gap_possible M hs)
    exact ⟨w, reset, bound.trans h⟩
  · exact Nat.find_min' (gap_possible M hs)

theorem rank_one (w : List α) :
    (states M w).card = 1 ↔ ∃ q, ∀ p, M.evalFrom p w = q := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := card_eq_one.mp h
    refine ⟨q, fun p => mem_singleton.mp ?_⟩
    rw [← hq]
    exact mem_image_of_mem _ (mem_univ p)
  · rintro ⟨q, hq⟩
    apply card_eq_one.mpr
    refine ⟨q, Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
    · intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      exact mem_singleton.mpr (hq x)
    · exact mem_image.mpr ⟨M.start, mem_univ _, hq _⟩

theorem B_le_iff_m (hs : Sync M) (t : ℕ) : B M hs ≤ t ↔ m M t = 1 := by
  rw [B_le_iff]
  constructor
  · rintro ⟨w, reset, bound⟩
    exact le_antisymm ((m_le M bound).trans ((rank_one M w).mpr reset).le) (m_pos M t)
  · intro h
    obtain ⟨w, he, bound⟩ := attain M t
    exact ⟨w, (rank_one M w).mp (he.trans h), bound⟩

/-- Immediately after the last compression achieving the minimum rank, no two states merge within t steps. -/
theorem independent (t : ℕ) :
    ∃ w : List α, (states M w).card = m M t ∧ gap M univ 0 w ≤ t ∧
      w.length ≤ (Fintype.card Q - m M t) * t ∧
      ∀ x ∈ states M w, ∀ y ∈ states M w, x ≠ y → ¬ Merges M t x y := by
  obtain ⟨p, e, cost⟩ := attain M t
  obtain ⟨w, eq, len, ok⟩ := shorten M cost
  change (states M w).card = (states M p).card at eq
  rw [card_univ, show (run M univ p).card = m M t from e] at len
  refine ⟨w, eq.trans e, by simpa using ok [] (Nat.zero_le _), len, ?_⟩
  intro x hx y hy ne merge
  obtain ⟨v, hv, drop⟩ := drop_of_merge M hx hy ne merge
  have upper := m_le M (ok v hv)
  rw [states, run_append] at upper
  exact (not_lt_of_ge (le_trans (eq.trans e).le upper)) drop

/-- Since the first compression takes 1 step, at most n−2 compressions remain. -/
theorem reset_bound (hs : Sync M) {t : ℕ} (bound : B M hs ≤ t) (hn : 2 ≤ Fintype.card Q) :
    ∃ w : List α, w.length ≤ 1 + (Fintype.card Q - 2) * t ∧
      ∃ q, ∀ p, M.evalFrom p w = q := by
  obtain ⟨w, reset, cost⟩ := (B_le_iff M hs t).mp bound
  have e := (rank_one M w).mpr reset
  obtain ⟨u, eq, len, _⟩ := reach_rank M cost (by omega)
  rw [e, Nat.sub_sub, one_add_one_eq_two] at len
  exact ⟨u, len, (rank_one M u).mp (eq.trans e)⟩

/-- If B ≤ 2n−3, then the reset threshold is at most 2n²−7n+7.
Move 7n to the left-hand side to avoid natural-number subtraction. -/
theorem quadratic (hs : Sync M) (hn : 2 ≤ Fintype.card Q)
    (bound : B M hs ≤ 2 * Fintype.card Q - 3) :
    ∃ w : List α, w.length + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 ∧
      ∃ q, ∀ p, M.evalFrom p w = q := by
  obtain ⟨w, len, reset⟩ := reset_bound M hs bound hn
  refine ⟨w, ?_, reset⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, show 2 + k - 2 = k by omega, show 2 * (2 + k) - 3 = 2*k + 1 by omega] at len
  rw [hk]
  nlinarith

end CernyBottleneck
