module

public import Cerny.DenseCuts
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

/-!
# Binary Tests Separating Pairs of Fibers

If two sets of sizes a and b have more than (a−1)(b−1) edges between them, the bipartite
complement has fewer than a+b−1 edges and is therefore disconnected.
Testing membership in a connected component on each side makes every pair with differing
answers an edge of the original graph.
-/

@[expose] public section

namespace CernyFibreCuts

open Finset CernyBlockCount CernyDenseCuts
open scoped Classical

variable {Q X : Type*} [DecidableEq Q] [DecidableEq X]
variable {G : Q → Finset Q} {U V S T : Finset Q}

private def available (G : Q → Finset Q) (S T : Finset Q) :=
  edges G S T + S.card + T.card ≤ S.card*T.card+1

private theorem extend (h : available G S T) {q r : Q} (hq : q ∉ S)
    (hr : r ∈ T) (miss : r ∉ G q) : available G (insert q S) T := by
  have lt : (G q ∩ T).card < T.card :=
    card_lt_card ((ssubset_iff_of_subset inter_subset_right).mpr
      ⟨r,hr,fun e => miss (mem_inter.mp e).1⟩)
  unfold available edges at *
  rw [sum_insert hq,card_insert_of_notMem hq]
  linarith only [lt,h]

private theorem swap (symm : ∀ q r, r ∈ G q ↔ q ∈ G r) :
    available G S T ↔ available G T S := by
  unfold available
  rw [flip symm S T,mul_comm S.card]
  omega

theorem disconnected (symm : ∀ q r, r ∈ G q ↔ q ∈ G r) (left : U.Nonempty) (right : V.Nonempty)
    (many : (U.card-1)*(V.card-1) < edges G U V) :
    ∃ S ⊆ U, ∃ T ⊆ V,
      (∃ q ∈ U, ∃ r ∈ V, decide (q ∈ S) ≠ decide (r ∈ T)) ∧
      ∀ q ∈ U, ∀ r ∈ V, decide (q ∈ S) ≠ decide (r ∈ T) → r ∈ G q := by
  let W := (U.powerset ×ˢ V.powerset).filter fun z => available G z.1 z.2 ∧ z.1.Nonempty
  have non : W.Nonempty := by
    obtain ⟨q,hq⟩ := left
    refine ⟨({q},∅),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
      (singleton_subset_iff.mpr hq),mem_powerset.mpr (empty_subset _)⟩,?_,singleton_nonempty _⟩⟩
    simp [available,edges]
  obtain ⟨⟨S,T⟩,h,large⟩ := exists_max_image W (fun z => z.1.card + z.2.card) non
  obtain ⟨prod,ok,pos⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp prod
  have l : S ⊆ U := mem_powerset.mp a
  have r : T ⊆ V := mem_powerset.mp b
  have ok' : available G S T := ok
  have pos' : S.Nonempty := pos
  have best (A B : Finset Q) (ha : A ⊆ U) (hb : B ⊆ V) (e : available G A B)
      (na : A.Nonempty) : A.card+B.card ≤ S.card+T.card :=
    large (A,B) (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr ha,mem_powerset.mpr hb⟩,e,na⟩)
  refine ⟨S,l,T,r,?_,?_⟩
  · obtain ⟨q,hq⟩ := pos'
    by_cases t : T = V
    · have ne : S ≠ U := by
        intro e
        rw [t,e] at ok'
        unfold available at ok'
        have h₁ := Nat.sub_add_cancel (show 1 ≤ U.card from card_pos.mpr left)
        have h₂ := Nat.sub_add_cancel (show 1 ≤ V.card from card_pos.mpr right)
        have eq := congrArg₂ (· * ·) h₁ h₂
        linarith only [eq,h₁,h₂,ok',many]
      obtain ⟨x,hx,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨l,ne⟩)
      obtain ⟨y,hy⟩ := right
      exact ⟨x,hx,y,hy,by simp [out,t,hy]⟩
    · obtain ⟨y,hy,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨r,t⟩)
      exact ⟨q,l hq,y,hy,by simp [hq,out]⟩
  · intro q hq z hz diff
    by_contra miss
    by_cases x : q ∈ S
    · have y : z ∉ T := fun e => diff (by simp [e,x])
      have add := extend ((swap symm).mp ok') y x (fun e => miss ((symm _ _).mpr e))
      have no := best S (insert z T) l (insert_subset hz r) ((swap symm).mpr add) pos'
      rw [card_insert_of_notMem y] at no
      omega
    · have y : z ∈ T := by by_contra e; exact diff (by simp [e,x])
      have no := best (insert q S) T (insert_subset hq l) r
        (extend ok' x y miss) (insert_nonempty _ _)
      rw [card_insert_of_notMem x] at no
      omega

variable [Fintype Q] [Fintype X] {π : Q → X} {Γ : X → Finset X} {P : ℕ}

abbrev Test (X Q : Type*) := X × Finset Q

def value (u : Test X Q) (q : Q) := decide (q ∈ u.2)

def checks (π : Q → X) (P : ℕ) (x : X) : Finset (Test X Q) :=
  if (block π x).card ≤ P then (block π x).powerset.image (Prod.mk x) else ∅

def family (π : Q → X) (P : ℕ) := univ.biUnion (checks π P)

omit [Fintype X] in
theorem checks_bound (π : Q → X) (P : ℕ) (S : Finset X) :
    (S.biUnion (checks π P)).card ≤ S.card * 2^P := by
  have b (x : X) (_ : x ∈ S) : (checks π P x).card ≤ 2^P := by
    unfold checks
    split
    next h =>
      apply card_image_le.trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) h
    next => simp
  have up := sum_le_sum b
  rw [sum_const,Nat.nsmul_eq_mul] at up
  exact card_biUnion_le.trans up

theorem cover {U : Finset (Test X Q)} (sub : U ⊆ family π P)
    {S : Finset X} (h : ∀ u ∈ U, u.1 ∈ S) : U.card ≤ S.card * 2^P := by
  apply le_trans _ (checks_bound π P S)
  apply card_le_card
  intro u hu
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp (sub hu)
  have e : u.1 = x := by
    unfold checks at hx
    split at hx
    · obtain ⟨T,_,rfl⟩ := mem_image.mp hx
      rfl
    · simp at hx
  exact mem_biUnion.mpr ⟨x,e ▸ h u hu,hx⟩

def linked (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) (u v : Test X Q) :=
  v.1 ∉ Γ u.1 ∧
  (∃ q ∈ block π u.1, ∃ r ∈ block π v.1, value u q ≠ value v r) ∧
  ∀ q ∈ block π u.1, ∀ r ∈ block π v.1, value u q ≠ value v r → r ∈ G q

noncomputable def links (π : Q → X) (P : ℕ) (G : Q → Finset Q) (Γ : X → Finset X)
    (u : Test X Q) := (family π P).filter fun v => u ∈ family π P ∧ linked π G Γ u v

theorem symmetric (π : Q → X) (P : ℕ) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (symX : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y) (u v : Test X Q) :
    v ∈ links π P G Γ u ↔ u ∈ links π P G Γ v := by
  have flip (a b : Test X Q) (h : b ∈ links π P G Γ a) : a ∈ links π P G Γ b := by
    obtain ⟨hb,ha,g,⟨q,hq,r,hr,e⟩,all⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,hb,fun t => g ((symX _ _).mpr t),⟨r,hr,q,hq,e.symm⟩,
      fun r h₁ q h₂ d => (symm _ _).mp (all q h₂ r h₁ d.symm)⟩
  exact ⟨flip u v,flip v u⟩

theorem witness (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    {x y : X} (small : (block π x).card ≤ P) (small' : (block π y).card ≤ P)
    (absent : y ∉ Γ x) (many : excess π x * excess π y < between π G x y) :
    ∃ u ∈ family π P, ∃ v ∈ links π P G Γ u, u.1 = x ∧ v.1 = y := by
  have pos (x : X) : (block π x).Nonempty := card_pos.mp (by rw [card_block onto]; omega)
  have big : excess π x * excess π y < edges G (block π x) (block π y) := by
    simpa only [between,edges,inter_comm (G _) _] using many
  obtain ⟨S,hs,T,ht,diff,all⟩ := disconnected symm (pos x) (pos y) big
  have incl (x : X) (sz : (block π x).card ≤ P) (S : Finset Q) (h : S ⊆ block π x) :
      (x,S) ∈ family π P := by
    apply mem_biUnion.mpr
    refine ⟨x,mem_univ _,?_⟩
    rw [checks,ite_eq_left sz]
    exact mem_image_of_mem _ (mem_powerset.mpr h)
  exact ⟨(x,S),incl x small S hs,(y,T),mem_filter.mpr
    ⟨incl y small' T ht,incl x small S hs,absent,diff,all⟩,rfl,rfl⟩

end CernyFibreCuts
