module

public import Cerny.Expansion
public import Cerny.Threshold

/-!
# Merge graph and transport by short words

Connect distinct pairs of points mergeable in length at most t. From the image X of a word v, read a short word
and then read v again to return to X. From changes in image size and merge-graph degrees,
estimate the error terms needed for the two-set expansion inequality.
-/

@[expose] public section

namespace CernyTransport

open Finset CernyReturn CernyThreshold CernyExpansion
open scoped Classical

variable {α Q X : Type*} (M : DFA α Q) (ι : X → Q)

section Graph

variable [Fintype X]

noncomputable def graph (t : ℕ) (x : X) : Finset X :=
  univ.filter fun y => y ≠ x ∧ Merges M t (ι x) (ι y)

variable {M ι} {x y : X} {s t u D : ℕ}

@[simp] theorem mem_graph : y ∈ graph M ι t x ↔ y ≠ x ∧ Merges M t (ι x) (ι y) := by
  simp [graph]

theorem sym (M : DFA α Q) (ι : X → Q) (t : ℕ) (x y : X) :
    y ∈ graph M ι t x ↔ x ∈ graph M ι t y :=
  ⟨fun h => by
    obtain ⟨hne, hm⟩ := mem_graph.mp h
    exact mem_graph.mpr ⟨hne.symm, hm.symm⟩,
   fun h => by
    obtain ⟨hne, hm⟩ := mem_graph.mp h
    exact mem_graph.mpr ⟨hne.symm, hm.symm⟩⟩

theorem graph_mono (h : s ≤ t) : graph M ι s x ⊆ graph M ι t x := by
  intro y hy
  obtain ⟨hne, merg⟩ := mem_graph.mp hy
  exact mem_graph.mpr ⟨hne, merg.mono h⟩

variable [DecidableEq X] {f : X → X}

theorem loss_of_univ (bound : Fintype.card X ≤ (univ.image f).card + D) (B : Finset X) :
    B.card ≤ (B.image f).card + D := by
  have h := card_union_le (B.image f) (Bᶜ.image f)
  rw [← image_union, union_compl] at h
  have small : (Bᶜ.image f).card ≤ Bᶜ.card := card_image_le
  have total := card_add_card_compl B
  omega

/-- Pull back both endpoints of an edge in the image across the prefix. -/
theorem row (w : List α) (hw : w.length + t ≤ u)
    (hf : ∀ x, ι (f x) = M.evalFrom (ι x) w) (x : X) (B : Finset X) :
    (graph M ι t (f x) ∩ B.image f).card ≤ (graph M ι u x ∩ B).card := by
  apply card_le_card_of_surjOn f
  intro y hy
  obtain ⟨edge, pre⟩ := mem_inter.mp hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp pre
  obtain ⟨hne, merg⟩ := mem_graph.mp edge
  rw [hf, hf] at merg
  exact ⟨z, mem_inter.mpr ⟨mem_graph.mpr
    ⟨fun h => hne (congrArg f h), merg.prepend w hw⟩, hz⟩, rfl⟩

/-- Bound the degree of any point y by the slightly later degree of a point x that maps to y. -/
theorem degree (w : List α) (hw : w.length + t ≤ u)
    (hf : ∀ x, ι (f x) = M.evalFrom (ι x) w)
    (bound : Fintype.card X ≤ (univ.image f).card + D) (x : X) :
    (graph M ι t (f x)).card ≤ (graph M ι u x).card + D := by
  have small := row w hw hf x univ
  rw [inter_univ] at small
  have cover := card_union_add_card_inter (graph M ι t (f x)) (univ.image f)
  have size := card_le_univ (graph M ι t (f x) ∪ univ.image f)
  omega

theorem nearly {r e : ℚ} (hr : 0 ≤ r) (he : r * D ≤ e) (w : List α)
    (hw : w.length + t ≤ u) (hf : ∀ x, ι (f x) = M.evalFrom (ι x) w)
    (bound : Fintype.card X ≤ (univ.image f).card + D)
    (change : ∀ x, (graph M ι u x).card ≤ (graph M ι t x).card + D) :
    Nearly (graph M ι t) r e f := by
  have lift {a b : ℕ} (le : a ≤ b + D) : r*a ≤ r*b+e := by
    have l := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr le) hr
    rw [Nat.cast_add, mul_add] at l
    exact l.trans (add_le_add le_rfl he)
  constructor
  · exact fun A => lift (loss_of_univ bound A)
  · intro x B
    apply lift
    have sub : graph M ι t x ⊆ graph M ι u x := graph_mono (by omega)
    have sd := card_sdiff_add_card_eq_card sub
    have cv : graph M ι u x ∩ B ⊆ (graph M ι t x ∩ B) ∪ (graph M ι u x \ graph M ι t x) := by
      intro y hy
      obtain ⟨hu,hb⟩ := mem_inter.mp hy
      by_cases ht : y ∈ graph M ι t x
      · exact mem_union_left _ (mem_inter.mpr ⟨ht,hb⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,ht⟩)
    have le := (row w hw hf x B).trans ((card_le_card cv).trans (card_union_le _ _))
    have gap := change x
    omega

theorem links_zero {S T : Finset X} (r : ℚ)
    (dis : ∀ x ∈ S, ∀ y ∈ T, x ≠ y → ¬ Merges M t (ι x) (ι y)) :
    links r (graph M ι t) S T = 0 := by
  have empty (x : X) (hx : x ∈ S) : graph M ι t x ∩ T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hg,ht⟩ := mem_inter.mp hy
    obtain ⟨hne, hm⟩ := mem_graph.mp hg
    exact dis x hx y ht hne.symm hm
  unfold links
  rw [sum_eq_zero fun x hx => by rw [empty x hx]; simp [mass], mul_zero]

end Graph

section Words

variable [Fintype Q] (v : List α) (π : Q → X)

def expand (w : List (Short α Q)) : List α := w.flatMap fun u => u.val ++ v

theorem length_expand (w : List (Short α Q)) :
    (expand v w).length ≤ w.length * (Fintype.card Q + v.length) := by
  induction w with
  | nil => simp [expand]
  | cons u w ih =>
    change (u.val ++ v ++ expand v w).length ≤ _
    rw [List.length_append, List.length_append, List.length_cons, Nat.succ_mul]
    have hl := u.property
    omega

theorem eval_expand (factor : ∀ q, ι (π q) = M.evalFrom q v) (w : List (Short α Q)) (x : X) :
    ι ((machine M ι π).evalFrom x w) = M.evalFrom (ι x) (expand v w) := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    change ι ((machine M ι π).evalFrom (π (M.evalFrom (ι x) u.val)) w) =
        M.evalFrom (ι x) (u.val ++ v ++ expand v w)
    rw [ih, factor, DFA.evalFrom_of_append, DFA.evalFrom_of_append]

variable [Fintype X] [DecidableEq X] [DecidableEq Q]

theorem rank_lift (factor : ∀ q, ι (π q) = M.evalFrom q v) (w : List α) (f : X → X)
    (hf : ∀ x, ι (f x) = M.evalFrom (ι x) w) :
    (univ.image (fun q => M.evalFrom q (v ++ w))).card ≤ (univ.image f).card := by
  apply card_le_card_of_surjOn ι
  intro q hq
  obtain ⟨p, _, rfl⟩ := mem_image.mp hq
  exact ⟨f (π p), mem_image_of_mem f (mem_univ _),
    by rw [hf, factor, DFA.evalFrom_of_append]⟩

theorem preserves (factor : ∀ q, ι (π q) = M.evalFrom q v)
    {r e : ℚ} {t u K D : ℕ} (hr : 0 ≤ r) (he : r * D ≤ e)
    (budget : (2*K+1) * (Fintype.card Q + v.length) + t ≤ u)
    (rank : ∀ w : List α, w.length + t ≤ u →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ w)).card + D)
    (change : ∀ x, (graph M ι u x).card ≤ (graph M ι t x).card + D) :
    Preserves (machine M ι π) (graph M ι t) r e K := by
  intro w hw
  have len := length_expand v w
  have limit := Nat.mul_le_mul_right (Fintype.card Q + v.length) hw
  have enough : (expand v w).length + t ≤ u := by omega
  refine nearly hr he (expand v w) enough (eval_expand M ι v π factor w) ?_ change
  exact (rank (expand v w) enough).trans
    (Nat.add_le_add_right (rank_lift M ι v π factor _ _ (eval_expand M ι v π factor w)) _)

/-- Identify the image of v with X. Bound by D both the degree increments from t to u and
the image-size loss after reading a word of length at most u−t following v. -/
theorem at_time (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    {r d e : ℚ} {t u K D : ℕ} (h : Bounds (graph M ι t) r K d e) (he : r * D ≤ e)
    (budget : (2*K+1) * (Fintype.card Q + v.length) + t ≤ u)
    (rank : ∀ w : List α, w.length + t ≤ u →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ w)).card + D)
    (change : ∀ x, (graph M ι u x).card ≤ (graph M ι t x).card + D)
    {S T : Finset X} (hs : 1 ≤ mass r S) (ht : 1 ≤ mass r T)
    (dis : ∀ x ∈ S, ∀ y ∈ T, x ≠ y → ¬ Merges M t (ι x) (ι y)) :
    mass r S + mass r T + d ≤ (K : ℚ)^2 + 20*K := by
  have keep := preserves M ι v π factor h.pos.le he budget rank change
  exact expansion h keep (one_step M ι π onto sc) (sync M ι π hsync) hs ht (links_zero r dis)

end Words

end CernyTransport
