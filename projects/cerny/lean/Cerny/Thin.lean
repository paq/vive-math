module

public import Cerny.StarCover

/-!
# Splitting images into the inside and outside of a set

Assume almost every state of a large set B appears in every short image.
Along a merge route leaving B, we count as exceptions only pairs whose states appear outside B simultaneously.
For pairs with only one state outside B, we use stars centered at each state.
-/

@[expose] public section

namespace CernyThin

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyFixedDepth CernyRankWindows CernySparseCore CernyStarCover
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {B : Finset Q} {U : Finset (Q × Q)}
variable {p c d t a b K : ℕ} {v : List α}

/-- Bounds both the states missing from short images and the pairs appearing outside simultaneously over all time. -/
structure Thin (M : DFA α Q) (B : Finset Q) (U : Finset (Q × Q)) (d p c : ℕ) : Prop where
  many : Fintype.card Q ≤ d*B.card
  missing : ∀ u : List α, c*u.length ≤ Fintype.card Q^2 →
    p*(B \ states M u).card ≤ Fintype.card Q
  pairs : p*U.card ≤ Fintype.card Q^2
  away : ∀ (u : List α) (x y : Q), x ∈ run M B u → y ∈ run M B u →
    x ≠ y → x ∉ B → y ∉ B → (x,y) ∈ U

omit [Fintype Q] in
/-- Counts only those allowed external pairs that can be reached via the same word. -/
theorem route (hs : Sync M) {R : Q → Q → Prop} {x y : Q}
    (hx : x ∈ B) (hy : y ∈ B) (hk : 0 < K)
    (good : ∀ (u : List α) (i j : Q), i ∈ run M B u → j ∈ run M B u → i ≠ j → R i j) :
    Route M K R x y := by
  obtain ⟨z,q,eq⟩ := hs
  have go (u : List α) (i j : Q) (hi : i ∈ run M B u) (hj : j ∈ run M B u)
      (same : M.evalFrom i z = M.evalFrom j z) : Route M K R i j := by
    clear eq
    induction z generalizing u i j with
    | nil =>
      simp only [DFA.evalFrom_nil] at same
      rw [same]
      exact Route.done _
    | cons l z ih =>
      by_cases e : i = j
      · rw [e]
        exact Route.done _
      refine Route.step _ _ [l] hk (good u i j hi hj e) (ih (u++[l]) _ _ ?_ ?_ ?_)
      · rw [run_append]; exact mem_image_of_mem _ hi
      · rw [run_append]; exact mem_image_of_mem _ hj
      · simpa only [DFA.evalFrom_nil,DFA.evalFrom_cons] using same
  exact go [] x y (by simpa [run]) (by simpa [run]) ((eq x).trans (eq y).symm)

private theorem choose_stars (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (x : ↥(states M v)) :
    ∃ f : Q → List α, ∀ q, (f q).length ≤ Fintype.card Q ∧ M.evalFrom x.val (f q) = q := by
  have ex (q : Q) : ∃ w : List α, w.length ≤ Fintype.card Q ∧ M.evalFrom x.val w = q := by
    obtain ⟨w,hw⟩ := sc x.val q
    obtain ⟨z,hz,hq⟩ := short_detect M {x.val} id
      (fun y => if y = q then 1 else 0) ⟨w,by simp [hw]⟩
    exact ⟨z,hz.le,by simpa using hq⟩
  exact Classical.axiomOfChoice ex

private def miss (M : DFA α Q) (B : Finset Q) (v : List α) (f : Q → List α) :=
  (univ : Finset Q).biUnion fun i =>
    (B \ states M (v++f i)).image fun j => (i,j)

private theorem size (h : Thin M B U d p c)
    (early : c*(Fintype.card Q+t) ≤ Fintype.card Q^2) (len : v.length ≤ t)
    {f : Q → List α} (short : ∀ q, (f q).length ≤ Fintype.card Q) :
    p*(miss M B v f).card ≤ Fintype.card Q^2 := by
  apply (Nat.mul_le_mul_left p (card_biUnion_le (s := (univ : Finset Q)) (t := fun i =>
    (B \ states M (v++f i)).image fun j => (i,j)))).trans
  rw [Finset.mul_sum]
  have le (i : Q) :
      p*((B \ states M (v++f i)).image fun j => (i,j)).card ≤ Fintype.card Q := by
    refine (Nat.mul_le_mul_left _ card_image_le).trans (h.missing _ ?_)
    apply le_trans _ early
    rw [List.length_append]
    exact Nat.mul_le_mul_left _ (by have := short i; omega)
  simpa only [sum_const,card_univ,smul_eq_mul,sq] using
    sum_le_sum (s := univ) (fun i _ => le i)

theorem access (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hs : Sync M)
    (h : Thin M B U d (12*a*(2*d)) c) (ha : 0 < a) (hd : 0 < d)
    (early : c*(Fintype.card Q+t) ≤ Fintype.card Q^2) (len : v.length ≤ t) :
    Accessible M (Subtype.val : ↥(states M v) → Q) a t (2*d) := by
  let n := Fintype.card Q
  let X := ↥(states M v)
  let Y := (univ : Finset X).filter fun x => x.val ∈ B
  have lost := h.missing v ((Nat.mul_le_mul_left c (show v.length ≤ n+t by omega)).trans early)
  have kept : B.card ≤ Y.card + (B \ states M v).card := by
    have sub : B ⊆ Y.image Subtype.val ∪ (B \ states M v) := by
      intro q hq
      by_cases e : q ∈ states M v
      · exact mem_union_left _ (mem_image.mpr ⟨⟨q,e⟩,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,e⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_right card_image_le _))
  have many : n ≤ 2*d*Y.card := by
    have factor : 2*d ≤ 12*a*(2*d) := Nat.le_mul_of_pos_left _ (by positivity)
    linarith only [h.many,Nat.mul_le_mul_left (2*d) kept,
      (Nat.mul_le_mul_right _ factor).trans lost]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by
    have := (CernyRankClock.card_pos M).trans_le many
    exact Nat.pos_of_mul_pos_left this)
  obtain ⟨f,hf⟩ := choose_stars sc x
  let W := univ.image fun i : Q => (x,f i)
  let E := miss M B v f
  let V := (E ∪ E.image Prod.swap) ∪ U
  have cost : 4*a*(2*d)*V.card ≤ n^2 := by
    have bound : V.card ≤ E.card + E.card + U.card := (card_union_le ..).trans
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)
    have paid := size h early len (f := f) fun q => (hf q).1
    change 12*a*(2*d)*E.card ≤ n^2 at paid
    linarith only [h.pairs,paid,Nat.mul_le_mul_left (4*a*(2*d)) bound]
  have one (i j : Q) (hj : j ∈ B) :
      Spoke M (Subtype.val : X → Q) W i j ∨ (i,j) ∈ E := by
    by_cases seen : j ∈ states M (v++f i)
    · rw [states,run_append] at seen
      obtain ⟨k,hk,eq⟩ := mem_image.mp seen
      exact Or.inl ⟨(x,f i),mem_image_of_mem _ (mem_univ i),⟨k,hk⟩,(hf i).2,eq⟩
    exact Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨j,mem_sdiff.mpr ⟨hj,seen⟩,rfl⟩⟩)
  refine ⟨x,Y,many,fun y hy => ⟨W,V,?_,?_,cost,?_⟩⟩
  · exact card_image_le.trans (by rw [card_univ]; exact Nat.le_mul_of_pos_left _ (by positivity))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hf i).1.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  · apply route hs (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by positivity)
    intro u i j hi hj ne
    by_cases q : j ∈ B
    · rcases one i j q with inside | outside
      · exact Or.inl inside
      exact Or.inr (Or.inr (mem_union_left _ (mem_union_left _ outside)))
    by_cases r : i ∈ B
    · rcases one j i r with inside | outside
      · exact Or.inr (Or.inl inside)
      exact Or.inr (Or.inr (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(j,i),outside,rfl⟩))))
    exact Or.inr (Or.inr (mem_union_right _ (h.away _ _ _ hi hj ne r q)))

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}

def FewOutside (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop) :=
  ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ, 0 < p → ∃ c N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → ∃ B U, Thin M B U d p c

omit [Fintype Q] [DecidableEq Q] in
theorem subcubic (conn : CernyRankClock.Connected F) (h : FewOutside F) :
    Subcubic F := by
  by_contra no
  obtain ⟨j,a,_,ha,fail⟩ := obstruction conn no
  obtain ⟨d,hd,all⟩ := h
  obtain ⟨c,N,ok⟩ := all (12*a*(2*d)) (by positivity)
  let b := 16*a*(2*d)^2+c
  obtain ⟨e,_,get⟩ := fail b (by unfold b; positivity)
  obtain ⟨α,Q,_,_,M,mem,hs,large,_,t,v,best,_,early,_,_,sparse⟩ := get N
  obtain ⟨B,U,thin⟩ := ok M mem hs large
  exact scarce ha (by positivity : 0 < 2*d) (Nat.le_add_right ..) early sparse
    (access (conn M mem hs) hs thin ha hd
      ((Nat.mul_le_mul_right _ (Nat.le_add_left c _)).trans early) best.short)

end CernyThin
