module

public import Cerny.Resolution

/-!
# Prefix-Stable Images and Small Fibers

Arrange J intervals of length 6n² and pick one where the minimum rank drops by at most n/J.
Prepending a short prefix to a word g attaining the minimum rank at the left endpoint loses
almost no outputs. Restrict g to the core and count outputs with small preimages along with all their inputs.
-/

@[expose] public section

namespace CernySurvival

open Finset CernyExpansion CernyRanks CernyReturn CernyIntervals CernyLinkExtrema
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g : List α} {J : ℕ}

/-- Outputs having at most k preimages in the core. -/
def few (f : X → Q) (k : ℕ) :=
  (univ.image f).filter (fun z => (univ.filter fun x => f x = z).card ≤ k)

omit [Fintype Q] in
theorem small_inputs (f : X → Q) (k : ℕ) :
    let h := (few f k).card
    ∃ P : Finset X,
      h ≤ P.card ∧ P.card ≤ k*h ∧
      (k+1)*(univ.image f).card + P.card ≤ Fintype.card X + (k+1)*h ∧
      ∀ A : Finset X, (A.image f).card + h ≤ (univ.image f).card + (P ∩ A).card := by
  intro h
  let Y := univ.image f
  let count (z : Q) := (univ.filter fun x => f x = z).card
  let B := Y.filter fun z => count z ≤ k
  let P := univ.filter fun x => f x ∈ B
  have sub : B ⊆ Y := filter_subset _ _
  have sz : (∑ z ∈ B, count z) = P.card := sum_card_fiberwise_eq_card_filter univ B f
  have eq : Y = univ.image f := rfl
  have pos (z : Q) (hz : z ∈ B) : 1 ≤ count z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hz)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have upper (z : Q) (hz : z ∈ B) : count z ≤ k := (mem_filter.mp hz).2
  have large (z : Q) (hz : z ∈ Y \ B) : k+1 ≤ count z :=
    Nat.lt_of_not_le fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  change ∃ P : Finset X, B.card ≤ P.card ∧ P.card ≤ k*B.card ∧
    (k+1)*Y.card + P.card ≤ Fintype.card X + (k+1)*B.card ∧
    ∀ A : Finset X, (A.image f).card + B.card ≤ (univ.image f).card + (P ∩ A).card
  refine ⟨P,?_,?_,?_,?_⟩
  · simpa only [sum_const,smul_eq_mul,mul_one,sz] using sum_le_sum pos
  · simpa only [sum_const,smul_eq_mul,mul_comm,sz] using sum_le_sum upper
  · have whole : (∑ z ∈ Y, count z) = Fintype.card X := by
      exact (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := Y)
        (fun x hx => mem_image_of_mem f hx)).symm.trans card_univ
    have a := sum_le_sum large
    rw [sum_const,smul_eq_mul] at a
    have b := sum_sdiff (f := count) sub
    rw [sz,whole] at b
    change (k+1)*Y.card + _ ≤ _
    linarith only [a,b,congrArg (· * (k+1)) (card_sdiff_add_card_eq_card sub)]
  intro A
  have l : (A.image f) ⊆ (Y \ B) ∪ (P ∩ A).image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : f x ∈ B
    · exact mem_union_right _ (mem_image_of_mem f (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hx⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩)
  have a := (card_le_card l).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [← eq]
  have := card_sdiff_add_card_eq_card sub
  omega

def Durable (M : DFA α Q) (J : ℕ) (g : List α) : Prop :=
  g.length ≤ J*(6*Fintype.card Q^2) ∧
    ∀ u : List α, u.length ≤ 6*Fintype.card Q^2 →
      (states M g).card ≤ (states M (u ++ g)).card + Fintype.card Q/J

omit [Fintype X] [DecidableEq X] in
theorem choose (M : DFA α Q) (hj : 0 < J) : ∃ g, Durable M J g := by
  let n := Fintype.card Q
  let t (i : ℕ) := i*(6*n^2)
  choose w spec using fun i => minimum M (t i)
  obtain ⟨i,hi,h⟩ := slow_step (n := n) hj (fun i => n-(states M (w i)).card) (Nat.sub_le _ _)
  refine ⟨w i,(spec i).short.trans (Nat.mul_le_mul_right _ hi.le),?_⟩
  intro u hu
  have ord := (spec (i+1)).low (u ++ w i) (by
    rw [List.length_append]
    change _ ≤ (i+1)*(6*n^2)
    rw [Nat.succ_mul]
    linarith only [show u.length ≤ 6*n^2 from hu,show (w i).length ≤ i*(6*n^2) from (spec i).short])
  have cap : (states M (w i)).card ≤ n := card_le_univ _
  change (states M (w i)).card ≤ _ + n/J
  omega

end CernySurvival
