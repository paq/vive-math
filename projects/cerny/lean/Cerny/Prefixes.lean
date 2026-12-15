module

public import Cerny.Intervals

/-!
# Analyzing images of long words via labels on short words

Suppose equal labels on two short words remain equal after appending the same
letter on the right. Whenever two states belong to the image of a long word,
they can be reached by two short words sharing the same label (not necessarily
the same word).
-/

@[expose] public section

namespace CernyPrefixes

open Finset CernyIntervals CernyRanks
open scoped Classical

variable {α Q C : Type*} [Fintype Q] [DecidableEq Q] [Fintype C]
variable {M : DFA α Q} {X : Finset Q} {L : ℕ} {f : List α → C}

/-- Collect state-label pairs until the process stabilizes. -/
private theorem stable (M : DFA α Q) (X : Finset Q) (f : List α → C)
    (len : Fintype.card C * Fintype.card Q < L) :
    ∃ j < L, ∀ w : List α, w.length ≤ j+1 → ∀ x ∈ run M X w,
      ∃ v : List α, v.length ≤ j ∧ f w = f v ∧ x ∈ run M X v := by
  let S (j : ℕ) := univ.filter fun z : C × Q =>
    ∃ w : List α, w.length ≤ j ∧ z.1 = f w ∧ z.2 ∈ run M X w
  have le : (S L).card ≤ Fintype.card C * Fintype.card Q := by
    simpa only [Fintype.card_prod] using card_le_univ (S L)
  obtain ⟨j,lt,eq⟩ := slow_step (show 0 < L by omega) (fun i => (S i).card) le
  rw [Nat.div_eq_of_lt len,Nat.add_zero] at eq
  have same : S j = S (j+1) := by
    apply eq_of_subset_of_card_le _ eq
    intro z hz
    obtain ⟨_,w,hw,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,w,by omega,h⟩
  refine ⟨j,lt,?_⟩
  intro w hw x hx
  have h : (f w,x) ∈ S j := by
    rw [same]
    exact mem_filter.mpr ⟨mem_univ _,w,hw,rfl,hx⟩
  exact (mem_filter.mp h).2

theorem witnesses (M : DFA α Q) (X : Finset Q)
    (len : Fintype.card C * Fintype.card Q < L)
    (step : ∀ w v : List α, w.length < L → v.length < L →
      f w = f v → ∀ b, f (w ++ [b]) = f (v ++ [b])) (w : List α) :
    ∃ c : C, ∀ x ∈ run M X w, ∃ v : List α, v.length < L ∧ f v = c ∧ x ∈ run M X v := by
  obtain ⟨j,lt,keep⟩ := stable M X f len
  have h (u : List α) :
      ∃ c : C, ∀ x ∈ run M X u, ∃ v : List α, v.length ≤ j ∧ f v = c ∧ x ∈ run M X v := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨f [],fun _ h => ⟨[],by simp,rfl,h⟩⟩
    | append_singleton u b ih =>
      obtain ⟨c,hc⟩ := ih
      by_cases empty : run M X u = ∅
      · rw [run_append,empty]
        exact ⟨c,by simp [run]⟩
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨v,hv,eq,_⟩ := hc x hx
      refine ⟨f (v ++ [b]),?_⟩
      rw [run_append]
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨t,ht,e,hit⟩ := hc z hz
      obtain ⟨t',ht',eq',hit'⟩ := keep (t ++ [b]) (by simp [ht]) (M.evalFrom z [b])
        (by rw [run_append]; exact mem_image_of_mem _ hit)
      exact ⟨t',ht',eq'.symm.trans (step t v (ht.trans_lt lt) (hv.trans_lt lt) (e.trans eq.symm) b),hit'⟩
  obtain ⟨c,hc⟩ := h w
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨v,hv,eq,hit⟩ := hc x hx
  exact ⟨v,hv.trans_lt lt,eq,hit⟩

end CernyPrefixes
