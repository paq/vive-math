module

public import Cerny.FixedDepth

/-!
# Outside pairs in a common image and time to first compression

A pair visited along a shortest compressing word is absent from every earlier
image. When counting pairs incident to an outside state p, we use the image at
the first step where p appears as an endpoint.
-/

@[expose] public section

namespace CernyOutside

open Finset CernyRanks CernyReturn CernyThreshold
open scoped Classical

variable {Q : Type*} [DecidableEq Q] {S : Finset Q} {t : ℕ}
variable {A E : Fin t → Finset Q} {N : Q → Finset Q}

/-- Sequence of rank-preserving images and pairs not seen earlier. -/
structure Record (S : Finset Q) (A E : Fin t → Finset Q) : Prop where
  size : ∀ i, (A i).card = S.card
  pair : ∀ i, (E i).card = 2
  inside : ∀ i, E i ⊆ A i
  fresh : ∀ i, ¬ E i ⊆ S
  later : ∀ i j, i < j → ¬ E j ⊆ A i

/-- Any partner of p appearing after the first time p is an endpoint lies outside the image at that time. -/
theorem Record.row (f : Record S A E) (p : Q) (N : Finset Q)
    (cover : ∀ i, p ∈ A i → ∀ q ∈ A i, q ∉ S → q ≠ p → q ∈ N) :
    (univ.filter fun i => p ∈ E i).card ≤ 2 + N.card := by
  let I := univ.filter fun i => p ∈ E i
  change I.card ≤ _
  by_cases non : I.Nonempty
  · let i := I.min' non
    have hp : p ∈ A i := f.inside i (mem_filter.mp (min'_mem I non)).2
    let B := (S \ A i) ∪ (N \ A i)
    have look : (I.erase i).image E ⊆ B.image (fun q => ({p,q} : Finset Q)) := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      have hj' := mem_of_mem_erase hj
      have lt : i < j := lt_of_le_of_ne (min'_le I j hj') (ne_of_mem_erase hj).symm
      have pj : p ∈ E j := (mem_filter.mp hj').2
      obtain ⟨q,hq,out⟩ := not_subset.mp (f.later i j lt)
      have ne : q ≠ p := fun h => out (h.symm ▸ hp)
      have mem : q ∈ B := by
        by_cases h : q ∈ S
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h,out⟩)
        · exact mem_union_right _ (mem_sdiff.mpr
            ⟨cover j (f.inside j pj) q (f.inside j hq) h ne,out⟩)
      exact mem_image.mpr ⟨q,mem,eq_of_subset_of_card_le
        (insert_subset pj (singleton_subset_iff.mpr hq)) (by simp [f.pair,ne.symm])⟩
    have inj : Function.Injective E := by
      intro a b he
      rcases lt_trichotomy a b with h|h|h
      · exact (f.later a b h (he ▸ f.inside a)).elim
      · exact h
      · exact (f.later b a h (he.symm ▸ f.inside b)).elim
    have cnt := (card_le_card look).trans card_image_le
    rw [card_image_of_injective _ inj,card_erase_of_mem (min'_mem I non)] at cnt
    have cap : A i \ S ⊆ insert p (N ∩ A i) := by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
      rcases eq_or_ne q p with rfl|ne
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_inter.mpr ⟨cover i hp q h1 h2 ne,h1⟩)
    have low := (card_le_card cap).trans (card_insert_le _ _)
    have same := card_sdiff_comm (f.size i)
    have count := card_sdiff_add_card_inter N (A i)
    have up : B.card ≤ (S \ A i).card + (N \ A i).card := card_union_le _ _
    omega
  · simp [not_nonempty_iff_eq_empty.mp non]

variable [Fintype Q]

theorem Record.count (f : Record S A E) (cover : ∀ p ∈ Sᶜ, ∀ i, p ∈ A i →
    ∀ q ∈ A i, q ∉ S → q ≠ p → q ∈ N p) :
    t ≤ 2 * (Fintype.card Q - S.card) + ∑ p ∈ Sᶜ, (N p).card := by
  have sub : univ ⊆ Sᶜ.biUnion (fun p => univ.filter fun i => p ∈ E i) := by
    intro i _
    obtain ⟨p,hp,out⟩ := not_subset.mp (f.fresh i)
    exact mem_biUnion.mpr ⟨p,mem_compl.mpr out,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have step := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p hp => f.row p (N p) (cover p hp)))
  simpa [sum_add_distrib,card_compl,mul_comm] using step

variable {α : Type*} {M : DFA α Q} {h : ℕ}

/-- Two outside states appear in the same image and do not merge within h steps from there. -/
noncomputable def outside (M : DFA α Q) (S : Finset Q) (t h : ℕ) (p : Q) :=
  Sᶜ.filter fun q => ¬ Merges M h p q ∧
    ∃ u : List α, u.length ≤ t ∧ p ∈ run M S u ∧ q ∈ run M S u

noncomputable def count (M : DFA α Q) (S : Finset Q) (t h : ℕ) :=
  ∑ p ∈ Sᶜ, (outside M S t h p).card

/-- Use t positive-length prefixes of a shortest compressing word. -/
theorem prefix_record (hs : Sync M) (big : 1 < S.card)
    (wait : ∀ w : List α, w.length ≤ t → S.card ≤ (run M S w).card) :
    ∃ (u : Fin t → List α) (E : Fin t → Finset Q),
      (∀ i, (u i).length = i.val+1) ∧ Record S (fun i => run M S (u i)) E := by
  let C (k : ℕ) := ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Merges M k p q
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  have ex : ∃ k, C k := ⟨_,x,hx,y,hy,ne,pair_time M hs x y⟩
  let L := Nat.find ex
  obtain ⟨p,hp,q,hq,pq,m⟩ := Nat.find_spec ex
  have late : t < L := by
    by_contra! le
    obtain ⟨z,hz,drop⟩ := drop_of_merge M hp hq pq m
    exact drop.not_ge (wait z (hz.trans le))
  have early (a b : Q) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) :
      ¬ Merges M (L-1) a b := fun hit =>
    Nat.find_min ex (by change L-1 < L; omega) ⟨a,ha,b,hb,ab,hit⟩
  obtain ⟨P⟩ := shortestPath_exists m (early p q hp hq pq)
  let k (i : Fin t) : Fin L := ⟨i.val+1,by omega⟩
  refine ⟨fun i => P.initial (k i),fun i => P.edge (k i),fun i => P.length_initial (k i),
    ?_,fun i => card_pair (P.distinct (k i)),?_,?_,?_⟩
  · intro i
    exact le_antisymm (run_le ..) (wait _ (by rw [P.length_initial]; exact i.isLt))
  · intro i
    obtain ⟨l,r⟩ := P.inside hp hq (k i)
    exact insert_subset l (singleton_subset_iff.mpr r)
  · intro i sub
    have l : P.left (k i) ∈ S := sub (mem_insert_self _ _)
    have r : P.right (k i) ∈ S := sub (mem_insert_of_mem (mem_singleton_self _))
    exact early _ _ l r (P.distinct _) ((P.merge_at (k i)).mono
      (Nat.sub_le_sub_left (by simp [k]) L))
  · intro i j lt sub
    obtain ⟨a,ha,e1⟩ := mem_image.mp (sub (show P.left (k j) ∈ P.edge (k j) from
      mem_insert_self _ _))
    obtain ⟨b,hb,e2⟩ := mem_image.mp (sub (show P.right (k j) ∈ P.edge (k j) from
      mem_insert_of_mem (mem_singleton_self _)))
    have ne : a ≠ b := by
      intro eq
      subst b
      exact P.distinct _ (e1.symm.trans e2)
    exact early a b ha hb ne (P.pullback
      (show k i < k j from Nat.succ_lt_succ lt)
      (by rw [e1]; exact mem_insert_self _ _)
      (by rw [e2]; exact mem_insert_of_mem (mem_singleton_self _)))

theorem obstruction (hs : Sync M) (big : 1 < S.card)
    (wait : ∀ w : List α, w.length ≤ t+h → S.card ≤ (run M S w).card) :
    t ≤ 2 * (Fintype.card Q - S.card) + count M S t h := by
  obtain ⟨u,E,sz,seq⟩ := prefix_record (t := t) hs big
    (fun w hw => wait w (hw.trans (Nat.le_add_right t h)))
  apply seq.count (N := outside M S t h)
  intro p _ i hp q hq out ne
  have len : (u i).length ≤ t := (sz i).le.trans i.isLt
  refine mem_filter.mpr ⟨mem_compl.mpr out,?_,u i,len,hp,hq⟩
  intro hit
  obtain ⟨w,hw,lt⟩ := drop_of_merge M hp hq ne.symm hit
  have bound := wait (u i ++ w) (by rw [List.length_append]; omega)
  rw [run_append] at bound
  exact lt.not_ge (le_trans (run_le ..) bound)

/-- It suffices to count only ordered outside pairs appearing in the same image. -/
theorem compress (hs : Sync M) (big : 1 < S.card)
    (budget : 2 * (Fintype.card Q - S.card) + count M S t h < t) :
    ∃ w : List α, w.length ≤ t+h ∧ (run M S w).card < S.card := by
  by_contra! wait
  exact budget.not_ge (obstruction hs big wait)

theorem clique (hs : Sync M) (big : 1 < S.card)
    (fast : ∀ p ∈ Sᶜ, ∀ q ∈ Sᶜ, Merges M h p q) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card Q-S.card)+1+h ∧
      (run M S w).card < S.card := by
  apply compress hs big
  have zero (p : Q) (hp : p ∈ Sᶜ) (s : ℕ) : outside M S s h p = ∅ :=
    eq_empty_of_forall_notMem fun q hq =>
      (mem_filter.mp hq).2.1 (fast p hp q (mem_filter.mp hq).1)
  unfold count
  rw [sum_eq_zero fun p hp => by rw [zero p hp,card_empty]]
  omega

/-- When at most one state leaves the image at a time, the waiting time is linear. -/
theorem one (hs : Sync M) (big : 1 < S.card)
    (scarce : ∀ u : List α, u.length ≤ 2*(Fintype.card Q-S.card)+1 →
      (run M S u \ S).card ≤ 1) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card Q-S.card)+1 ∧
      (run M S w).card < S.card := by
  apply compress (h := 0) hs big
  unfold count
  suffices ∀ p ∈ Sᶜ, outside M S (2*(Fintype.card Q-S.card)+1) 0 p = ∅ by
    rw [sum_eq_zero fun p hp => by rw [this p hp, card_empty]]
    omega
  intro p hp
  apply eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨ho,ne,u,le,h1,h2⟩ := mem_filter.mp hq
  have eq := card_le_one_iff.mp (scarce u le)
    (mem_sdiff.mpr ⟨h1,mem_compl.mp hp⟩) (mem_sdiff.mpr ⟨h2,mem_compl.mp ho⟩)
  exact ne (eq ▸ Merges.refl _ _ _)

open CernyFixedDepth

/-- If no extension within the price reduces the rank, then after every short
    extension many outside pairs remain that appear together and take long to merge. -/
theorem frozen_count (hs : Sync M) {a b : ℕ} {v : List α}
    (stop : ¬ Progress M a b v) (big : 1 < (states M v).card)
    (u : List α) (cheap : a*(u.length + (t+h)) ≤ b) :
    t ≤ 2 * (Fintype.card Q - (states M v).card) + count M (states M (v++u)) t h := by
  have wait (z : List α) (len : z.length ≤ t+h) :
      (states M v).card ≤ (run M (states M (v++u)) z).card := by
    have r := frozen stop [] (u++z) ((Nat.mul_le_mul_left a
      (by simpa only [List.length_append,List.length_nil,zero_add] using
        Nat.add_le_add_left len u.length)).trans cheap)
    rw [List.nil_append,← List.append_assoc,rest,rest] at r
    rw [run,states_append]
    omega
  have eq : (states M (v++u)).card = (states M v).card := by
    apply le_antisymm
    · rw [← states_append]
      exact run_le ..
    · simpa [run] using wait [] (Nat.zero_le _)
  have h1 := obstruction (t := t) (h := h) hs (S := states M (v++u)) (by omega)
    (fun z hz => eq.le.trans (wait z hz))
  rwa [eq] at h1

/-- An upper bound on the number of such pairs yields a general fixed-depth upper bound. -/
theorem fixed (hs : Sync M) (k A : ℕ) (hk : 0 < k)
    (step : let n := Fintype.card Q
            let b := n^2 + 2*k*A*n
            ∀ v, Affordable M (2*k) b v → n < k*rest M v →
              ∃ (u : List α) (t h : ℕ), 2*k*(u.length+(t+h)) ≤ b ∧
                2*(n-(states M v).card)+count M (states M (v++u)) t h < t) :
    ∃ w : List α, k*w.length ≤ (Fintype.card Q)^3 + k*A*(Fintype.card Q)^2 ∧
      ∃ z, ∀ x, M.evalFrom x w = z := by
  apply fixed_bound hs k A hk
  dsimp only
  intro v paid high
  by_contra stop
  obtain ⟨u,t,h,h1,h2⟩ := step v paid high
  have big : 1 < (states M v).card := by
    by_contra! low
    rw [rest,Nat.sub_eq_zero_of_le low,Nat.mul_zero] at high
    omega
  exact h2.not_ge (frozen_count hs stop big u h1)

end CernyOutside
