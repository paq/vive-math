module

public import Cerny.Bottleneck

/-!
# Short words prepended to a word of specified rank

Fix a word v of rank r and an r-element set S. Let wv be a shortest word ending in v that
compresses S. For every nonempty proper prefix u of w, Su meets each fiber of v in exactly
one state. The linear span of the differences χ_{Su} − χ_S has dimension at most n−r. On the
other hand, evaluating these differences on suffixes of w yields a triangular matrix, so they are linearly independent.
-/

@[expose] public section

namespace CernyOrbitSpan

open Finset CernyRanks CernyReturn CernyThreshold CernyBottleneck
open scoped Classical

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

/-- If uv does not compress S, the images of the states of S visit every state of Qv once each. -/
private theorem sum_full {S : Finset Q} {v u : List α}
    (rank : (states M v).card = S.card) (full : S.card ≤ (run M S (u ++ v)).card)
    (g : Q → ℚ) :
    ∑ x ∈ S, g (M.evalFrom x (u ++ v)) = ∑ y ∈ states M v, g y := by
  have inj : Set.InjOn (fun x => M.evalFrom x (u ++ v)) ↑S :=
    card_image_iff.mp (le_antisymm (run_le M _ _) full)
  have sub : run M S (u ++ v) ⊆ states M v := by
    rw [run_append]
    exact image_subset_image (subset_univ _)
  rw [← eq_of_subset_of_card_le sub (rank.le.trans full)]
  exact (sum_image inj).symm

/-- Concatenates the prefix up to cut i with the suffix from cut j.
When i < j the resulting word is shorter than the original, so the corresponding matrix entry is 0. -/
private theorem cuts_le {S : Finset Q} {v w : List α} (rank : (states M v).card = S.card)
    (drop : (run M S (w ++ v)).card < S.card)
    (minimal : ∀ u : List α, u.length < w.length → S.card ≤ (run M S (u ++ v)).card) :
    w.length - 1 ≤ Fintype.card Q - S.card := by
  by_cases hw : w.length = 0
  · simp [hw]
  have empty := minimal [] (Nat.pos_of_ne_zero hw)
  obtain ⟨y, hy, miss⟩ := exists_mem_notMem_of_card_lt_card (drop.trans_eq rank.symm)
  let f (q : Q) : ℚ := if q = y then 1 else 0
  have total : ∑ q ∈ states M v, f q = 1 := by simp [f, hy]
  have zero : ∑ x ∈ S, f (M.evalFrom x (w ++ v)) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (fun e => miss (mem_image.mpr ⟨x, hx, e⟩))
  let P (i : Fin (w.length - 1)) := w.take (i.val + 1)
  let R (i : Fin (w.length - 1)) := w.drop (i.val + 1)
  let point (j : Fin (w.length - 1)) (q : Q) := f (M.evalFrom q (R j ++ v))
  let row (i : Fin (w.length - 1)) (g : Q → ℚ) :=
    ∑ x ∈ S, g (M.evalFrom x (P i)) - ∑ x ∈ S, g x
  have entry (i j) :
      row i (point j) = (∑ x ∈ S, f (M.evalFrom x ((P i ++ R j) ++ v))) - 1 := by
    have short : (R j).length < w.length := by simp only [R, List.length_drop]; omega
    have one := (sum_full M rank (minimal _ short) f).trans total
    simp only [row, point, one]
    simp only [DFA.evalFrom_of_append]
  -- Choose each element of S as the representative of the fiber it belongs to.
  let : Nonempty Q := ⟨M.start⟩
  let π (q : Q) := M.evalFrom q v
  let σ := Function.invFunOn π (↑S : Set Q)
  have inj : Set.InjOn π ↑S :=
    card_image_iff.mp (le_antisymm (run_le M S v) empty)
  have back (x : Q) (hx : x ∈ S) : σ (π x) = x := inj.leftInvOn_invFunOn hx
  let diff (q : Q) (g : Q → ℚ) := g q - g (σ (π q))
  let basis (q : ↥Sᶜ) := diff q.val
  rw [← card_compl, ← Fintype.card_coe]
  apply CernyRectangles.triangular_bound point row basis
  · intro i
    rw [entry, show P i ++ R i = w from List.take_append_drop _ _, zero]
    simp
  · intro i j hij
    have short : (P i ++ R j).length < w.length := by
      simp only [P, R, List.length_append, List.length_take, List.length_drop]
      omega
    rw [entry, sum_full M rank (minimal _ short) f, total, sub_self]
  · intro i
    have short : (P i).length < w.length := by simp only [P, List.length_take]; omega
    have repr : row i = ∑ x ∈ S, diff (M.evalFrom x (P i)) := by
      funext g
      have eq := (sum_full M rank (minimal _ short) (fun q => g (σ q))).trans
        (sum_full M rank empty (fun q => g (σ q))).symm
      simp only [List.nil_append, DFA.evalFrom_of_append] at eq
      simp only [row, Finset.sum_apply, diff, sum_sub_distrib, π, eq]
      exact congrArg (_ - ·) (sum_congr rfl fun x hx => congrArg g (back x hx).symm)
    rw [repr]
    apply Submodule.sum_mem
    intro x _
    by_cases hx : M.evalFrom x (P i) ∈ S
    · rw [show diff (M.evalFrom x (P i)) = 0 by funext g; simp [diff, back _ hx]]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨_, mem_compl.mpr hx⟩, rfl⟩

/-- The word prepended to v to compress S can be chosen of length at most n−r+1. -/
theorem short_prepend (hs : Sync M) {S : Finset Q} {v : List α}
    (size : 2 ≤ S.card) (rank : (states M v).card = S.card) :
    ∃ w : List α, w.length ≤ Fintype.card Q - S.card + 1 ∧
      (run M S (w ++ v)).card < S.card := by
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ (run M S (w ++ v)).card < S.card
  have ex : ∃ k, P k := by
    obtain ⟨w, q, reset⟩ := hs
    refine ⟨_, w, rfl, ?_⟩
    rw [run_append]
    apply lt_of_le_of_lt (run_le M _ _)
    have sub : run M S w ⊆ {q} := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      exact mem_singleton.mpr (reset z)
    exact (card_le_card sub).trans_lt (by rw [card_singleton]; omega)
  obtain ⟨w, hw, drop⟩ := Nat.find_spec ex
  refine ⟨w, ?_, drop⟩
  have h := cuts_le M rank drop fun u hu =>
    le_of_not_gt (fun h => Nat.find_min ex (hu.trans_eq hw) ⟨u, rfl, h⟩)
  omega

omit [Fintype Q] in
/-- An independent set in the graph of pairs mergeable within length t cannot be compressed within t steps. -/
theorem card_run_of_independent {t : ℕ} {S : Finset Q} {w : List α}
    (ind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M t x y) (len : w.length ≤ t) :
    (run M S w).card = S.card := by
  apply card_image_iff.mpr
  intro x hx y hy e
  by_contra ne
  exact ind x hx y hy ne ⟨w, len, e⟩

/-- Suppose the graph of pairs mergeable within length t has an independent set of size r.
Then t < |v| + n − r + 1 holds for every word v of rank r. -/
theorem independent_lt (hs : Sync M) {t r : ℕ} {S : Finset Q} {v : List α}
    (hr : 2 ≤ r) (size : S.card = r) (rank : (states M v).card = r)
    (ind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M t x y) :
    t < v.length + (Fintype.card Q - r) + 1 := by
  obtain ⟨w, len, drop⟩ := short_prepend M hs (hr.trans_eq size.symm) (rank.trans size.symm)
  by_contra! h
  exact drop.ne (card_run_of_independent M ind (by rw [List.length_append]; omega))

/-- Setting the compression gap to at least |v| + n − r + 1 makes the minimum rank strictly less than r. -/
theorem m_lt_of_rank (hs : Sync M) {t r : ℕ} {v : List α}
    (hr : 2 ≤ r) (rank : (states M v).card = r)
    (len : v.length + (Fintype.card Q - r) + 1 ≤ t) : m M t < r := by
  obtain ⟨w, hw, _, _, ind⟩ := independent M t
  by_contra! h
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (h.trans_eq hw.symm)
  exact (independent_lt M hs hr size rank fun x hx y hy => ind x (sub hx) y (sub hy)).not_ge len

/-- If a word of rank r has length at most n−r, then compression gap 2(n−r)+1 reduces the rank below r. -/
theorem m_lt (hs : Sync M) {r : ℕ} {v : List α} (hr : 2 ≤ r)
    (rank : (states M v).card = r) (len : v.length ≤ Fintype.card Q - r) :
    m M (2 * (Fintype.card Q - r) + 1) < r :=
  m_lt_of_rank M hs hr rank (by omega)

end CernyOrbitSpan
