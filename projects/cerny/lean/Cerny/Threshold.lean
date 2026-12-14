module

public import Cerny.Sample
public import Mathlib.Computability.DFA

/-!
# From shortest merging words of pairs to the sampling inequality

Apply each prefix of a shortest merging word to the two points to form a sequence of undirected edges.
Pulling back both endpoints of a subsequent edge lying in the time-i image to the initial set,
concatenating prefix i with the suffix from the subsequent edge yields a shorter merging word.
-/

@[expose] public section

namespace CernyThreshold

open Finset
open scoped Classical

variable {α Q : Type*} {M : DFA α Q} {l t u k D : ℕ} {x y p q : Q}

/-- Two points can be sent to the same state by a word of length at most t; equal points use the empty word. -/
def Merges (M : DFA α Q) (t : ℕ) (x y : Q) : Prop :=
  ∃ w : List α, w.length ≤ t ∧ M.evalFrom x w = M.evalFrom y w

theorem Merges.refl (M : DFA α Q) (t : ℕ) (x : Q) : Merges M t x x :=
  ⟨[], Nat.zero_le _, rfl⟩

theorem Merges.symm (h : Merges M t x y) : Merges M t y x := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw, e.symm⟩

theorem Merges.mono (h : Merges M t x y) (ht : t ≤ u) : Merges M u x y := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw.trans ht, e⟩

theorem Merges.prepend (w : List α)
    (h : Merges M t (M.evalFrom x w) (M.evalFrom y w)) (ht : w.length + t ≤ u) :
    Merges M u x y := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨w ++ v, by rw [List.length_append]; omega, by simpa only [DFA.evalFrom_of_append] using e⟩

theorem Merges.of_mem [DecidableEq Q] (h : Merges M t x y)
    (hp : p ∈ ({x,y} : Finset Q)) (hq : q ∈ ({x,y} : Finset Q)) : Merges M t p q := by
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Merges.refl _ _ _
  · exact h
  · exact h.symm
  · exact Merges.refl _ _ _

/-- Specify a shortest word of length l that merges two points. -/
structure ShortestPath (M : DFA α Q) (l : ℕ) (x y : Q) where
  word : List α
  length : word.length = l
  merge : M.evalFrom x word = M.evalFrom y word
  minimal : ¬ Merges M (l-1) x y

theorem shortestPath_exists (h : Merges M l x y) (hprev : ¬ Merges M (l-1) x y) :
    Nonempty (ShortestPath M l x y) := by
  obtain ⟨w, hw, e⟩ := h
  have hl : ¬ w.length ≤ l-1 := fun h' => hprev ⟨w,h',e⟩
  exact ⟨⟨w, by omega, e, hprev⟩⟩

namespace ShortestPath

variable (P : ShortestPath M l x y)

include P in
theorem positive : 0 < l := by
  have h := P.length
  exact Nat.pos_of_ne_zero (fun he => P.minimal ⟨P.word, by omega, P.merge⟩)

include P in
theorem ne : x ≠ y := by
  intro h
  apply P.minimal
  rw [h]
  exact Merges.refl _ _ _

def initial (i : Fin l) := P.word.take i.val

def terminal (i : Fin l) := P.word.drop i.val

def left (i : Fin l) := M.evalFrom x (P.initial i)

def right (i : Fin l) := M.evalFrom y (P.initial i)

theorem length_initial (i : Fin l) : (P.initial i).length = i.val := by
  rw [initial, List.length_take, P.length, min_eq_left i.isLt.le]

theorem length_terminal (i : Fin l) : (P.terminal i).length = l - i.val := by
  rw [terminal, List.length_drop, P.length]

theorem merge_at (i : Fin l) : Merges M (l - i.val) (P.left i) (P.right i) := by
  refine ⟨P.terminal i, (P.length_terminal i).le, ?_⟩
  simpa only [left, right, initial, terminal, ← DFA.evalFrom_of_append, List.take_append_drop]
    using P.merge

theorem minimal_at (i : Fin l) : ¬ Merges M (l - i.val - 1) (P.left i) (P.right i) := by
  intro h
  exact P.minimal (h.prepend (P.initial i) (by rw [P.length_initial]; omega))

theorem distinct (i : Fin l) : P.left i ≠ P.right i := by
  intro he
  apply P.minimal_at i
  rw [he]
  exact Merges.refl _ _ _

variable [DecidableEq Q]

/-- Undirected edge at each step up to just before the merge. -/
def edge (i : Fin l) : Finset Q := {P.left i, P.right i}

/-- Image of the starting set X under the same prefix. -/
def images (X : Finset Q) (i : Fin l) := X.image fun z => M.evalFrom z (P.initial i)

theorem inside {X : Finset Q} (hx : x ∈ X) (hy : y ∈ X) (i : Fin l) :
    P.left i ∈ P.images X i ∧ P.right i ∈ P.images X i :=
  ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩

/-- Pull back the time-j edge from the time-i image; no condition on the choice of preimages is needed. -/
theorem pullback {i j : Fin l} (hij : i < j)
    (hp : M.evalFrom p (P.initial i) ∈ P.edge j)
    (hq : M.evalFrom q (P.initial i) ∈ P.edge j) :
    Merges M (l-1) p q := by
  apply ((P.merge_at j).of_mem hp hq).prepend (P.initial i)
  rw [P.length_initial]
  omega

theorem edge_ne {i j : Fin l} (hij : i < j) : P.edge i ≠ P.edge j := by
  intro e
  apply P.minimal
  apply P.pullback hij
  · rw [← e]; exact mem_insert_self _ _
  · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)

/-- No undirected edge ever repeats. -/
theorem unique : Function.Injective P.edge := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (P.edge_ne hij h).elim
  · exact hij
  · exact (P.edge_ne hij h.symm).elim

open CernySample

theorem incident {X : Finset Q} {i j : Fin l} {z : Q}
    (hj : j ∈ after P.left P.right (P.images X) i) (hz : z ∈ P.edge j) :
    z ∈ P.images X i ∧ ∃ r ∈ P.images X i, r ≠ z ∧ P.edge j = {z,r} := by
  obtain ⟨_,ha,hb⟩ := mem_after.mp hj
  simp only [edge, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨ha, _, hb, (P.distinct j).symm, rfl⟩
  · exact ⟨hb, _, ha, P.distinct j, pair_comm _ _⟩

/-- Fix a preimage p of z. Every subsequent edge incident to z appears among the edges obtained
by mapping points of X that merge with p via a short word back into the image. -/
theorem degree_at_le_neighbors (X : Finset Q) (i : Fin l) {z : Q}
    (hp : M.evalFrom p (P.initial i) = z) :
    degree P.left P.right (after P.left P.right (P.images X) i) z ≤
      (X.filter fun q => q ≠ p ∧ Merges M (l-1) p q).card := by
  let J := (after P.left P.right (P.images X) i).filter fun j => z ∈ P.edge j
  let U := X.filter fun q => q ≠ p ∧ Merges M (l-1) p q
  let f (q : Q) : Finset Q := {z, M.evalFrom q (P.initial i)}
  have sub : J.image P.edge ⊆ U.image f := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hz⟩ := mem_filter.mp hj
    obtain ⟨_,r,hr,hrz,heq⟩ := P.incident ha hz
    obtain ⟨q,hq,hqr⟩ := mem_image.mp hr
    have hne : q ≠ p := by
      intro h
      exact hrz (hqr.symm.trans (h ▸ hp))
    have hmerge : Merges M (l-1) p q := by
      apply P.pullback (mem_after.mp ha).1
      · rwa [hp]
      · rw [hqr, heq]
        simp
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hq,hne,hmerge⟩, ?_⟩
    simp only [heq, f, hqr]
  calc
    J.card = (J.image P.edge).card := (card_image_of_injective _ P.unique).symm
    _ ≤ (U.image f).card := card_le_card sub
    _ ≤ U.card := card_image_le

theorem degree_bound {X : Finset Q}
    (bound : ∀ p ∈ X, (X.filter fun q => q ≠ p ∧ Merges M (l-1) p q).card ≤ k)
    (i : Fin l) (z : Q) :
    degree P.left P.right (after P.left P.right (P.images X) i) z ≤ k := by
  by_cases hz : z ∈ P.images X i
  · obtain ⟨p,hp,he⟩ := mem_image.mp hz
    exact (P.degree_at_le_neighbors X i he).trans (bound p hp)
  · have empty : ((after P.left P.right (P.images X) i).filter fun j => z ∈ P.edge j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact hz (P.incident (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
    change ((after P.left P.right (P.images X) i).filter fun j => z ∈ P.edge j).card ≤ k
    simp [empty]

end ShortestPath

variable [Fintype Q] [DecidableEq Q] {X : Finset Q}

/-- Restrict the image-complement upper bound over all short words to the shortest path. -/
theorem ShortestPath.size (P : ShortestPath M l x y)
    (rank : ∀ w : List α, w.length ≤ l → (X.image fun p => M.evalFrom p w)ᶜ.card ≤ D)
    (i : Fin l) : (P.images X i)ᶜ.card ≤ D :=
  rank (P.initial i) (by rw [P.length_initial]; exact i.isLt.le)

/-- Finite sampling inequality for the length of a shortest merging word. -/
theorem pairs (m : ℕ) [NeZero m] {d : ℕ} (hx : x ∈ X) (hy : y ∈ X)
    (h : Merges M l x y) (hprev : ¬ Merges M (l-1) x y)
    (bound : ∀ p ∈ X, (X.filter fun q => q ≠ p ∧ Merges M (l-1) p q).card ≤ k)
    (rank : ∀ w : List α, w.length ≤ l → (X.image fun p => M.evalFrom p w)ᶜ.card ≤ D)
    (cut : D + t ≤ m*d) :
    l * m^2 * t^2 ≤ m^4 * t^2 * (d+2).choose 2 +
      l * (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) := by
  obtain ⟨P⟩ := shortestPath_exists h hprev
  exact CernySample.pairs m P.left P.right (P.images X) P.distinct P.unique
    (P.inside hx hy) (P.size rank) (P.degree_bound bound) cut

/-- Polynomial upper bound on a shortest merging word of length l.
Assume each point merges with at most k others via short words, and at most D points fall outside the image.
Positivity of the length and distinctness of the two points follow from h and hprev. -/
theorem pairs_polynomial (m t : ℕ) [NeZero m] (hx : x ∈ X) (hy : y ∈ X)
    (h : Merges M l x y) (hprev : ¬ Merges M (l-1) x y)
    (bound : ∀ p ∈ X, (X.filter fun q => q ≠ p ∧ Merges M (l-1) p q).card ≤ k)
    (rank : ∀ w : List α, w.length ≤ l → (X.image fun p => M.evalFrom p w)ᶜ.card ≤ D) :
    2 * l * m^2 * t^2 ≤ m^2 * t^2 * (D+t+3*m) * (D+t+2*m) +
      2 * l * (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) := by
  obtain ⟨P⟩ := shortestPath_exists h hprev
  exact CernySample.pairs_polynomial m t P.left P.right (P.images X) P.distinct P.unique
    (P.inside hx hy) (P.size rank) (P.degree_bound bound)

omit [Fintype Q] in
/-- Whenever the set of points mergeable with p grows, pick one newly added point. -/
theorem exists_new_neighbor
    (grow : (X.filter fun q => q ≠ p ∧ Merges M t p q).card <
      (X.filter fun q => q ≠ p ∧ Merges M u p q).card) :
    ∃ q ∈ X, q ≠ p ∧ Merges M u p q ∧ ¬ Merges M t p q := by
  obtain ⟨q,hq,hprev⟩ := exists_mem_notMem_of_card_lt_card grow
  obtain ⟨hx,hne,hu⟩ := mem_filter.mp hq
  exact ⟨q,hx,hne,hu,fun ht => hprev (mem_filter.mpr ⟨hx,hne,ht⟩)⟩

/-- Apply the upper bound directly at the first time l when the maximum degree exceeds k. -/
theorem first_degree (m t : ℕ) [NeZero m]
    (bound : ∀ p ∈ X, (X.filter fun q => q ≠ p ∧ Merges M (l-1) p q).card ≤ k)
    (hit : ∃ p ∈ X, k < (X.filter fun q => q ≠ p ∧ Merges M l p q).card)
    (rank : ∀ w : List α, w.length ≤ l → (X.image fun p => M.evalFrom p w)ᶜ.card ≤ D) :
    2 * l * m^2 * t^2 ≤ m^2 * t^2 * (D+t+3*m) * (D+t+2*m) +
      2 * l * (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) := by
  obtain ⟨p,hp,hk⟩ := hit
  obtain ⟨q,hq,_,h,hprev⟩ := exists_new_neighbor (lt_of_le_of_lt (bound p hp) hk)
  exact pairs_polynomial m t hp hq h hprev bound rank

end CernyThreshold
