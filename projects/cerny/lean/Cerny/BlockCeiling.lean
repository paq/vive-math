module

public import Cerny.BlockSpread

/-!
# Upper bound on the minimum rank in a shared distribution

In an automaton with 4-state columns, suppose a distribution preserves the
average inflow into C and assigns positive probability to a word changing its
cardinality. Then some sample has rank at most m/4+1.
-/

@[expose] public section

namespace CernyBlockCeiling

open Finset CernyRanks CernyBlockFlow CernyBlockFlow.Letter CernyBlockColumns
open CernyOverlay CernyRandomBlocks CernyBlockDrift CernyBlockLaw CernyBlockSpread
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

local notation "M" => machine m

def core (m : ℕ) : Finset (State m) := univ.image C

theorem core_card (m : ℕ) : (core m).card = m := by
  rw [core,card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]

omit [NeZero m] in
private theorem core_mem (i : Fin m) : C i ∈ core m := mem_image_of_mem _ (mem_univ _)

private theorem in_rep (i : Fin m) : lift (CernyBlockClock.rep i) ∈ insert (D 0) (core m) := by
  by_cases h : i = 0
  · subst i
    simp [CernyBlockClock.rep,lift,D]
  · simpa [CernyBlockClock.rep,h,lift,C,D] using core_mem i

private def stopAt (v : List Letter) (i : Fin m) := (M).evalFrom (lift (CernyBlockClock.rep i)) v

/-- Immediately after the last b read, at most one state remains outside C. -/
private theorem outside (v : List Letter) :
    ∃ y : State m, ∀ i : Fin m, stopAt v i ∈ insert y (core m) := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨D 0,in_rep⟩
  | append_singleton v l ih =>
    obtain ⟨y,h⟩ := ih
    by_cases hB : l = b
    · subst l
      refine ⟨D 0,fun i => ?_⟩
      rw [stopAt,DFA.evalFrom_of_append]
      exact in_rep (column (stopAt v i))
    refine ⟨(M).step y l,fun i => ?_⟩
    rw [stopAt,DFA.evalFrom_of_append]
    change (M).step (stopAt v i) l ∈ _
    rcases mem_insert.mp (h i) with eq | hi
    · rw [eq]
      exact mem_insert_self ..
    obtain ⟨j,_,e⟩ := mem_image.mp hi
    rw [← e]
    apply mem_insert_of_mem
    cases l with
    | b => contradiction
    | a => exact core_mem (j+1)
    | c => exact core_mem j

private theorem cuts (w : List Letter) (drop : count (core m) w < m) :
    ∃ u v, b ∉ u ∧ w = u ++ b :: v := by
  have hit : b ∈ w := by
    by_contra no
    have closed (i : Fin m) : (M).evalFrom (C i) w ∈ core m := by
      clear drop
      induction w generalizing i with
      | nil => exact core_mem i
      | cons l w ih =>
        simp only [List.mem_cons,not_or] at no
        cases l with
        | b => exact (no.1 rfl).elim
        | a => exact ih no.2 (i+1)
        | c => exact ih no.2 i
    have sub : core m ⊆ CernyTrace.pre M univ (core m) w := by
      intro q h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact CernyTrace.mem_pre.mpr ⟨mem_univ _,closed i⟩
    have := card_le_card sub
    rw [core_card] at this
    exact drop.not_ge this
  clear drop
  induction w with
  | nil => simp at hit
  | cons l w ih =>
    by_cases h : l = b
    · exact ⟨[],w,by simp,by rw [h]; rfl⟩
    obtain ⟨u,v,no,rfl⟩ := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm h))
    exact ⟨l::u,v,by simp [Ne.symm h,no],rfl⟩

theorem rank_drop (w : List Letter) (drop : count (core m) w < m) :
    4*((states M w).card - 1) ≤ m := by
  obtain ⟨u,v,free,rfl⟩ := cuts (m:=m) w drop
  let f (i : Fin m) : ℕ := if stopAt v i ∈ core m then 1 else 0
  let I := univ.filter (fun i : Fin m => stopAt v i ∈ core m)
  have act (x : State m) : (M).evalFrom x (u ++ b::v) = stopAt v (dst u x) := by
    rw [DFA.evalFrom_of_append]
    rfl
  obtain ⟨y,h⟩ := outside (m:=m) v
  have sub : states M (u ++ b::v) ⊆ insert y (I.image (stopAt v)) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    rw [act]
    rcases mem_insert.mp (h (dst u t)) with eq | he
    · rw [eq]
      exact mem_insert_self ..
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  have rank := (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  obtain ⟨p,q,eq⟩ := before m u free
  have hs := eq f
  have sz : ∑ i, f i = I.card := by simp [f,sum_boole,I]
  have total : ∑ x : State m, f (dst u x) = count (core m) (u ++ b :: v) := by
    simp only [f,sum_boole,count,CernyTrace.pre,act,Nat.cast_id]
  rw [sz,total] at hs
  have one : f p ≤ 1 := by unfold f; split <;> omega
  omega

/-- Preserving average inflow ensures that any detected set becomes strictly smaller under some sample. -/
theorem decrease {α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q} {P : Mix α}
    (bal : Balanced A P) (B : Finset Q)
    (hit : 0 < P.mean fun w => if (CernyTrace.pre A univ B w).card ≠ B.card then 1 else 0) :
    ∃ w ∈ P.words, 0 < P.p w ∧ (CernyTrace.pre A univ B w).card < B.card := by
  let g (w : List α) := (CernyTrace.pre A univ B w).card
  let f (w : List α) : ℝ := if g w ≠ B.card then 1 else 0
  have eq (w : List α) : ∑ x ∈ B, (size A w x:ℝ) = g w := by
    have h : ∑ x ∈ B, size A w x = g w := by
      unfold size CernyProfile.fiber g CernyTrace.pre
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      by_cases yes : A.evalFrom y w ∈ B
      · rw [sum_eq_single_of_mem _ yes,ite_eq_left yes,ite_eq_left rfl]
        intro x _ ne
        exact ite_eq_right (Ne.symm ne)
      rw [ite_eq_right yes]
      apply sum_eq_zero
      intro x hx
      exact ite_eq_right (fun h : A.evalFrom y w = x => yes (h.symm ▸ hx))
    exact_mod_cast h
  have mass : P.mean (fun w => (g w:ℝ)) = B.card := by
    simp_rw [← eq]
    rw [← Mix.sum P B (fun x w => (size A w x:ℝ))]
    change ∑ x ∈ B, incoming A P x = _
    simp [bal _]
  by_contra! no
  have bound : P.mean (fun w => (B.card:ℝ) + f w) ≤ P.mean (fun w => (g w:ℝ)) := by
    apply sum_le_sum
    intro w hw
    rcases (P.pos w hw).eq_or_lt with zero | pos
    · rw [← zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ pos.le
    have le : B.card ≤ g w := no w hw pos
    change (B.card:ℝ) + f w ≤ g w
    unfold f
    split
    · next ne => exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_ne le (Ne.symm ne)))
    · simpa using (show (B.card:ℝ) ≤ g w by exact_mod_cast le)
  rw [Mix.add,Mix.const,mass] at bound
  change 0 < P.mean f at hit
  linarith

/-- Under a distribution satisfying both the detection and average conditions,
    at least one sample compresses to at most 1/16 of the states plus 1. -/
theorem ceiling {P : Mix Letter} (bal : Balanced M P) (det : Detects M (4*m) P) :
    ∃ w ∈ P.words, 0 < P.p w ∧ 4*((states M w).card - 1) ≤ m := by
  have mp := NeZero.pos m
  have non : (core m).Nonempty := ⟨C 0,core_mem 0⟩
  have out : ∃ q, q ∉ core m := ⟨D 0,by simp [core,D,C]⟩
  have seen := det (core m) non out (by rw [core_card]; omega)
  have pos : 0 < (1:ℝ)/Fintype.card (State m) := by rw [order]; positivity
  obtain ⟨w,hw,p,drop⟩ := decrease bal _ (pos.trans_le seen)
  rw [core_card] at drop
  exact ⟨w,hw,p,rank_drop w drop⟩

end CernyBlockCeiling
