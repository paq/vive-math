module

public import Cerny.Prefixes

/-!
# Extending binary observations to arbitrary lengths

Suppose every image under a short word meets only one of two sets and intersects it
in at least K points. Splitting the images distinguished by a short suffix into two groups
eliminates at least K points from the union of each group. The depth of this branching
bounds the number of future observation patterns. Finiteness of the alphabet is not assumed.
-/

@[expose] public section

namespace CernyObservations

open Finset CernyIntervals CernyRanks
open scoped Classical

variable {α Q W I : Type*} [DecidableEq Q] {K B N R : ℕ}

/-- Branch only when there is a test producing differing answers. -/
private theorem decision (Y : W → Finset Q) (f : W → I → Bool) (Z : I → Bool → Finset Q)
    (sep : ∀ w v i, f w i ≠ f v i →
      K ≤ (Y w ∩ Z i (f w i)).card ∧ Disjoint (Y v) (Z i (f w i)))
    (S : Finset Q) (bound : S.card < (B+1)*K) :
    ∃ T : Finset (I → Bool), T.card ≤ 2^B ∧ ∀ w, Y w ⊆ S → f w ∈ T := by
  induction B generalizing S
  all_goals
    by_cases pair : ∃ w v, Y w ⊆ S ∧ Y v ⊆ S ∧ f w ≠ f v
    case neg =>
      by_cases ex : ∃ w, Y w ⊆ S
      · obtain ⟨w,hw⟩ := ex
        refine ⟨{f w},by rw [card_singleton]; exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
        exact fun v hv => mem_singleton.mpr (by_contra fun e => pair ⟨v,w,hv,hw,e⟩)
      · exact ⟨∅,by simp,fun w hw => (ex ⟨w,hw⟩).elim⟩
    obtain ⟨w,v,hw,hv,ne⟩ := pair
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    have lose (a b : W) (ha : Y a ⊆ S) (h : f a i ≠ f b i) :
        (S \ Z i (f a i)).card + K ≤ S.card :=
      (Nat.add_le_add_left ((sep a b i h).1.trans (card_le_card
        (inter_subset_inter ha (Subset.refl _)))) _).trans_eq (card_sdiff_add_card_inter _ _)
    have left := lose w v hw diff
    have right := lose v w hv diff.symm
  · simp at bound; omega
  · rename_i j ih
    rw [Nat.succ_mul] at bound
    obtain ⟨A,hA,coverA⟩ := ih (S \ Z i (f w i)) (by omega)
    obtain ⟨D,hD,coverD⟩ := ih (S \ Z i (f v i)) (by omega)
    refine ⟨A ∪ D, (card_union_le _ _).trans (by rw [pow_succ]; omega),?_⟩
    intro u hu
    by_cases g : f w i = f u i
    · have miss := (sep v u i (fun h => diff (g.trans h.symm))).2
      exact mem_union_right _ (coverD u fun q hq => mem_sdiff.mpr
        ⟨hu hq,disjoint_left.mp miss hq⟩)
    · have miss := (sep w u i g).2
      exact mem_union_left _ (coverA u fun q hq => mem_sdiff.mpr
        ⟨hu hq,disjoint_left.mp miss hq⟩)

variable [Fintype Q] {M : DFA α Q} {X : Finset Q} {P : Bool → Finset Q} {f : List α → Bool}

structure Clear (M : DFA α Q) (X : Finset Q) (P : Bool → Finset Q)
    (f : List α → Bool) (K L : ℕ) : Prop where
  many : ∀ w : List α, w.length ≤ L → K ≤ (run M X w ∩ P (f w)).card
  only : ∀ w : List α, w.length ≤ L → ∀ b, f w ≠ b → Disjoint (run M X w) (P b)

private def view (f : List α → Bool) (j : ℕ) (w u : List α) :=
  if u.length ≤ j then f (w ++ u) else false

private theorem patterns (h : Clear M X P f K (N+R)) (big : Fintype.card Q < (B+1)*K)
    (j : ℕ) (hj : j ≤ R) :
    ∃ T : Finset (List α → Bool), T.card ≤ 2^B ∧
      ∀ g, g ∈ T ↔ ∃ w : List α, w.length ≤ N ∧ view f j w = g := by
  let W := {w : List α // w.length ≤ N}
  let Y (w : W) := run M X w.val
  let Z (i : List α) (b : Bool) := univ.filter fun q => M.evalFrom q i ∈ P b
  let F (w : W) := view f j w.val
  have sep (w v : W) (i : List α) (e : F w i ≠ F v i) :
      K ≤ (Y w ∩ Z i (F w i)).card ∧ Disjoint (Y v) (Z i (F w i)) := by
    have hi : i.length ≤ j := by
      by_contra a
      simp [F,view,a] at e
    simp only [F,view,ite_eq_left hi] at e ⊢
    have hw (a : W) : (a.val ++ i).length ≤ N+R := by
      rw [List.length_append]; exact Nat.add_le_add a.property (hi.trans hj)
    constructor
    · apply (h.many _ (hw w)).trans
      rw [run_append]
      apply card_le_card_of_surjOn (fun q => M.evalFrom q i)
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
      exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩,rfl⟩
    · have d := h.only _ (hw v) _ e.symm
      rw [run_append] at d
      exact disjoint_left.mpr fun q hq hiq =>
        disjoint_left.mp d (mem_image_of_mem _ hq) (mem_filter.mp hiq).2
  obtain ⟨U,hu,inc⟩ := decision Y F Z sep univ (by simpa using big : (univ : Finset Q).card < (B+1)*K)
  let T := U.filter fun g => ∃ w : List α, w.length ≤ N ∧ view f j w = g
  refine ⟨T,(card_filter_le _ _).trans hu,?_⟩
  intro g
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact mem_filter.mpr ⟨inc ⟨w,hw⟩ (subset_univ _),w,hw,rfl⟩

theorem propagate (h : Clear M X P f K (N+R)) (big : Fintype.card Q < (B+1)*K)
    (hr : 2^B < R) (hn : 2^B * Fintype.card Q < N) (w : List α) :
    ∃ b, ∀ q ∈ run M X w, ∀ a, q ∈ P a → b = a := by
  choose! T size which using patterns h big
  obtain ⟨j,hj,count⟩ := slow_step (Nat.zero_lt_of_lt hr) (fun i => (T i).card) (size R le_rfl)
  rw [Nat.div_eq_of_lt hr,Nat.add_zero] at count
  let cut (g : List α → Bool) (u : List α) := if u.length ≤ j then g u else false
  have cut_view (u : List α) : cut (view f (j+1) u) = view f j u := by
    funext z
    by_cases e : z.length ≤ j
    · simp [cut,view,e,e.trans (Nat.le_succ j)]
    · simp [cut,view,e]
  have eq : (T (j+1)).image cut = T j := by
    ext g
    rw [mem_image,which j hj.le]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (which (j+1) hj z).mp hz
      exact ⟨u,hu,(cut_view _).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,(which (j+1) hj _).mpr ⟨u,hu,rfl⟩,cut_view _⟩
  have inj : Set.InjOn cut ↑(T (j+1)) :=
    card_image_iff.mp (le_antisymm card_image_le (eq.symm ▸ count))
  let label (u : List α) : ↥(T j) := ⟨view f j (if u.length ≤ N then u else []),
    (which j hj.le _).mpr ⟨_,by split <;> first | assumption | simp,rfl⟩⟩
  have val (u : List α) (hu : u.length < N) : (label u).val = view f j u := by
    simp [label,hu.le]
  have step (u v : List α) (hu : u.length < N) (hv : v.length < N)
      (same : label u = label v) (a : α) : label (u ++ [a]) = label (v ++ [a]) := by
    have e : view f (j+1) u = view f (j+1) v :=
      inj ((which (j+1) hj _).mpr ⟨u,hu.le,rfl⟩) ((which (j+1) hj _).mpr ⟨v,hv.le,rfl⟩)
        (by rw [cut_view,cut_view,← val u hu,← val v hv,same])
    apply Subtype.ext
    have le (z : List α) (hz : z.length < N) : (z ++ [a]).length ≤ N := by simp; omega
    simp only [label,ite_eq_left (le u hu),ite_eq_left (le v hv)]
    funext i
    by_cases hi : i.length ≤ j
    · simpa [view,hi] using congrFun e (a :: i)
    · simp [view,hi]
  have card : Fintype.card ↥(T j) * Fintype.card Q < N := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (size j hj.le)).trans_lt hn
  obtain ⟨c,hc⟩ := CernyPrefixes.witnesses M X card step w
  refine ⟨c.val [],?_⟩
  intro q hq a ha
  obtain ⟨u,hu,eq,hit⟩ := hc q hq
  rw [← eq,val _ hu]
  simp only [view,List.length_nil,Nat.zero_le,↓reduceIte,List.append_nil]
  exact by_contra fun g => disjoint_left.mp (h.only u (by omega) a g) hit ha

end CernyObservations
