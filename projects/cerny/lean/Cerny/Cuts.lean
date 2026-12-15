module

public import Cerny.Ranks

/-!
# Cutting a shortest reset word at two positions

We map all states reached by the left cut into the set of states that the suffix
after the right cut sends to a single state. Any word satisfying just this condition
cannot be shorter than the excised segment.
-/

@[expose] public section

namespace CernyCuts

open Finset CernyRanks CernyReturn

variable {α Q : Type*} (M : DFA α Q) {w : List α} {q : Q} {i j : ℕ}

/-- When comparing minimality, the final target state may differ. -/
structure Shortest (w : List α) (q : Q) : Prop where
  reset : ∀ p, M.evalFrom p w = q
  minimal : ∀ (v : List α) (z : Q), (∀ p, M.evalFrom p v = z) → w.length ≤ v.length

theorem exists_shortest (hs : Sync M) : ∃ (w : List α) (q : Q), Shortest M w q := by
  let P (k : ℕ) := ∃ (v : List α) (z : Q), v.length = k ∧ ∀ p, M.evalFrom p v = z
  have ex : ∃ k, P k := by
    obtain ⟨w, q, hw⟩ := hs
    exact ⟨_, w, q, rfl, hw⟩
  classical
  obtain ⟨w, q, he, hw⟩ := Nat.find_spec ex
  exact ⟨w, q, hw, fun v z hv => he.le.trans (Nat.find_min' ex ⟨v, z, rfl, hv⟩)⟩

variable [Fintype Q] [DecidableEq Q]

/-- Set of reachable states after reading i letters. -/
def front (w : List α) (i : ℕ) := states M (w.take i)

/-- Set of states sent to the target state by the remaining suffix. -/
def back (w : List α) (q : Q) (j : ℕ) : Finset Q :=
  univ.filter fun p => M.evalFrom p (w.drop j) = q

theorem mem_back {p : Q} : p ∈ back M w q j ↔ M.evalFrom p (w.drop j) = q := by
  simp [back]

theorem front_mem (w : List α) (i : ℕ) (p : Q) :
    M.evalFrom p (w.take i) ∈ front M w i :=
  mem_image_of_mem _ (mem_univ p)

/-- The middle segment can be replaced freely as long as it maps the states reached at i into the preimage of the target after j. -/
theorem bridge_lower (h : Shortest M w q) (hj : j ≤ w.length) {v : List α} {z : Q}
    (ok : run M (front M w i) v ⊆ back M w z j) :
    j - i ≤ v.length := by
  have bound := h.minimal (w.take i ++ v ++ w.drop j) z (by
    intro p
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    exact (mem_back M).mp (ok (mem_image_of_mem _ (front_mem M w i p))))
  simp only [List.length_append, List.length_take, List.length_drop] at bound
  omega

/-- The segment excised from the original word achieves the lower bound. -/
theorem bridge (h : Shortest M w q) (hij : i ≤ j) (hj : j ≤ w.length) :
    ∃ v : List α, v.length = j - i ∧ run M (front M w i) v = front M w j ∧
      run M (front M w i) v ⊆ back M w q j ∧
      ∀ (u : List α) (z : Q), run M (front M w i) u ⊆ back M w z j → v.length ≤ u.length := by
  let v := (w.drop i).take (j - i)
  have len : v.length = j - i := by simp only [v, List.length_take, List.length_drop]; omega
  have arrive : run M (front M w i) v = front M w j := by
    unfold front states v
    rw [← run_append, ← List.take_add, Nat.add_sub_of_le hij]
  refine ⟨v, len, arrive, ?_, fun _ _ ok => len.le.trans (bridge_lower M h hj ok)⟩
  rw [arrive]
  intro y hy
  obtain ⟨p, _, rfl⟩ := mem_image.mp hy
  rw [mem_back, ← DFA.evalFrom_of_append, List.take_append_drop]
  exact h.reset _

/-- Take a set at the cut that contains the prefix image and is merged by the suffix. -/
def At (w : List α) (q : Q) (i : ℕ) (S : Finset Q) : Prop :=
  front M w i ⊆ S ∧ S ⊆ back M w q i

theorem front_at (h : Shortest M w q) (i : ℕ) : At M w q i (front M w i) := by
  refine ⟨Subset.rfl, ?_⟩
  intro z hz
  obtain ⟨p, _, rfl⟩ := mem_image.mp hz
  rw [mem_back, ← DFA.evalFrom_of_append, List.take_append_drop]
  exact h.reset _

/-- Two cuts containing the same set lie at the same distance from the start, even in different shortest reset words. -/
theorem position_le {v : List α} {z : Q} {S T : Finset Q}
    (hv : Shortest M v z) (hj : j ≤ v.length) (hs : At M w q i S) (ht : At M v z j T)
    (sub : S ⊆ T) : j ≤ i := by
  have b := hv.minimal (w.take i ++ v.drop j) z (by
    intro p
    rw [DFA.evalFrom_of_append]
    exact (mem_back M).mp (ht.2 (sub (hs.1 (front_mem M w i p)))))
  rw [List.length_append, List.length_take, List.length_drop] at b
  omega

theorem position_unique {v : List α} {z : Q} {S : Finset Q}
    (hw : Shortest M w q) (hv : Shortest M v z) (hi : i ≤ w.length) (hj : j ≤ v.length)
    (hs : At M w q i S) (ht : At M v z j S) : i = j :=
  le_antisymm (position_le M hw hi ht hs Subset.rfl) (position_le M hv hj hs ht Subset.rfl)

/-- The remaining minimum reset length of S is exactly |w| - i. -/
theorem remaining (h : Shortest M w q) {S : Finset Q} (hs : At M w q i S) :
    (∀ p ∈ S, M.evalFrom p (w.drop i) = q) ∧
      ∀ (v : List α) (z : Q), (∀ p ∈ S, M.evalFrom p v = z) → w.length - i ≤ v.length := by
  refine ⟨fun _ hp => (mem_back M).mp (hs.2 hp), ?_⟩
  intro v z reset
  have b := h.minimal (w.take i ++ v) z (by
    intro p
    rw [DFA.evalFrom_of_append]
    exact reset _ (hs.1 (front_mem M w i p)))
  rw [List.length_append, List.length_take] at b
  omega

end CernyCuts
