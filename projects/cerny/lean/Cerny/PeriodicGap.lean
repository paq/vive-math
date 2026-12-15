module

public import Cerny.Bottleneck

/-!
# Compression gap under repetition of a single word

Assume the image after reading one period is contained in the initial set. Whenever compression
occurs in the second or any later period, it also occurred at the same position in the previous period.
Hence the compression gap does not exceed one period length. Starting from all states, the inclusion always holds.
-/

@[expose] public section

namespace CernyPeriodicGap

open Finset CernyRanks CernyBottleneck CernyReturn

variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

/-- Number of steps elapsed since the last compression upon finishing the word. -/
private def age (S : Finset Q) (d : ℕ) : List α → ℕ
  | [] => d
  | a :: v =>
    let T := run M S [a]
    age T (if T.card < S.card then 0 else d + 1) v

private theorem age_le (S : Finset Q) (d : ℕ) (v : List α) :
    age M S d v ≤ d + v.length := by
  induction v generalizing S d with
  | nil => simp [age]
  | cons a v ih =>
    rw [age, List.length_cons]
    exact le_trans (ih _ _) (by split <;> omega)

private theorem gap_append (S : Finset Q) (d : ℕ) (u v : List α) :
    gap M S d (u ++ v) = max (gap M S d u) (gap M (run M S u) (age M S d u) v) := by
  induction u generalizing S d with
  | nil => simp [age, gap, run_nil]
  | cons a u ih =>
    rw [List.cons_append, run_cons]
    simp only [gap, age]
    split <;> simp only [ih, max_assoc]

private theorem gap_succ (S : Finset Q) (d : ℕ) (v : List α) :
    gap M S (d + 1) v ≤ gap M S d v + 1 := by
  induction v generalizing S d with
  | nil => simp [gap]
  | cons a v ih =>
    simp only [gap]
    split
    · omega
    · exact ih _ _

/-- Two states that merge in a smaller set also merge in a larger set containing it. -/
private theorem drop_of_subset {S T : Finset Q} (sub : T ⊆ S) {a : α}
    (drop : (run M T [a]).card < T.card) : (run M S [a]).card < S.card := by
  apply lt_of_le_of_ne (run_le M _ _)
  intro e
  exact drop.ne (card_image_iff.mpr (fun _ hx _ hy => card_image_iff.mp e (sub hx) (sub hy)))

/-- Even adding the trailing elapsed steps from the previous period at the start of the next period stays within one period. -/
private theorem next_gap {S T : Finset Q} (sub : T ⊆ S) (d : ℕ) (v : List α) :
    gap M T (age M S d v) v ≤ v.length := by
  induction v generalizing S T d with
  | nil => simp [gap]
  | cons a v ih =>
    rw [age, gap, List.length_cons]
    by_cases h : (run M T [a]).card < T.card
    · rw [ite_eq_left h, ite_eq_left (drop_of_subset M sub h)]
      have := age_le M (run M S [a]) 0 v
      have := gap_le M (run M T [a]) 0 v
      omega
    · rw [ite_eq_right h]
      refine (gap_succ M _ _ _).trans (Nat.succ_le_succ ?_)
      exact ih (S := run M S [a]) (image_subset_image sub) _

/-- Only for the first period is the initial elapsed count d included in the compression gap. -/
theorem gap_repeat {S : Finset Q} {v : List α} (sub : run M S v ⊆ S) (d k : ℕ) :
    gap M S d (List.replicate k v).flatten ≤ max (gap M S d v) v.length := by
  induction k generalizing S d with
  | zero => simp [gap]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, gap_append]
    refine max_le (le_max_left _ _) (le_trans (ih (S := run M S v) ?_ _) ?_)
    · exact image_subset_image sub
    · exact max_le ((next_gap M sub d v).trans (le_max_right _ _)) (le_max_right _ _)

theorem gap_powers_of_subset {S : Finset Q} {v : List α} (sub : run M S v ⊆ S) (k : ℕ) :
    gap M S 0 (List.replicate k v).flatten ≤ v.length :=
  (gap_repeat M sub 0 k).trans (max_le (by simpa using gap_le M S 0 v) le_rfl)

/-- Switches to period v after prefix u; it suffices to check the compression gap up through the first period. -/
theorem gap_append_powers {S : Finset Q} {u v : List α}
    (sub : run M (run M S u) v ⊆ run M S u) (d k : ℕ) :
    gap M S d (u ++ (List.replicate k v).flatten) ≤ max (gap M S d (u ++ v)) v.length := by
  rw [gap_append, gap_append M S d u v, max_assoc]
  exact max_le_max le_rfl (gap_repeat M sub _ k)

variable [Fintype Q]

theorem gap_powers (v : List α) (k : ℕ) :
    gap M univ 0 (List.replicate k v).flatten ≤ v.length :=
  gap_powers_of_subset M (subset_univ _) k

theorem m_le_powers {t : ℕ} {v : List α} (len : v.length ≤ t) (k : ℕ) :
    m M t ≤ (states M (List.replicate k v).flatten).card :=
  m_le M ((gap_powers M v k).trans len)

theorem m_le_append_powers {t : ℕ} {u v : List α} (sub : run M (states M u) v ⊆ states M u)
    (first : gap M univ 0 (u ++ v) ≤ t) (len : v.length ≤ t) (k : ℕ) :
    m M t ≤ (states M (u ++ (List.replicate k v).flatten)).card :=
  m_le M ((gap_append_powers M (S := univ) (u := u) sub 0 k).trans (max_le first len))

theorem B_le_period (hs : Sync M) {v : List α} {k : ℕ}
    (reset : (states M (List.replicate k v).flatten).card = 1) :
    B M hs ≤ v.length :=
  (B_le_iff M hs _).mpr ⟨_, (rank_one M _).mp reset, gap_powers M v k⟩

end CernyPeriodicGap
