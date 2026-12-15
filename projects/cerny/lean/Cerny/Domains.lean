module

public import Cerny.StarCover

/-!
# Segment images of a partitioned reset word

Suppose the image of each segment is contained in one of a few prescribed images.
Sum the differences between each image's rank and the minimum rank of short words.
If this total is sufficiently small, we secure the graph degree required for
merging at arbitrary depth.
-/

@[expose] public section

namespace CernyDomains

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyFixedDepth CernyRankWindows CernySparseCore
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {W : Finset (List α)} {X : Finset Q}
variable {A H d T K a b j n : ℕ}

/-- The reset word splits into segments of length at most A, each with image contained in some Qu. -/
def Blocks (M : DFA α Q) (A : ℕ) (W : Finset (List α)) :=
  ∃ (L : List (List α)) (q : Q), (∀ x, M.evalFrom x L.flatten = q) ∧
    ∀ l ∈ L, l.length ≤ A ∧ ∃ u ∈ W, states M l ⊆ states M u

def holes (M : DFA α Q) (X : Finset Q) (W : Finset (List α)) :=
  W.biUnion fun u => states M u \ run M X u

def excess (M : DFA α Q) (W : Finset (List α)) (z : List α) :=
  ∑ u ∈ W, ((states M u).card - (states M z).card)

theorem holes_le :
    (holes M X W).card ≤ ∑ u ∈ W, ((states M u).card - (run M X u).card) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro u _
  exact (card_sdiff_of_subset (show run M X u ⊆ states M u from
    image_mono _ (subset_univ _))).le

def outside (M : DFA α Q) (X : Finset Q) (W : Finset (List α)) :=
  ((holes M X W) ×ˢ (univ : Finset Q)) ∪ ((univ : Finset Q) ×ˢ (holes M X W))

theorem outside_le :
    (outside M X W).card ≤ 2*Fintype.card Q*(holes M X W).card := by
  apply (card_union_le ..).trans
  rw [card_product,card_product,card_univ]
  exact le_of_eq (by ring)

theorem Blocks.route (h : Blocks M A W) (x y : ↥X) :
    Route M A (fun p q =>
      Together M (Subtype.val : ↥X → Q) (insert [] W) p q ∨ (p,q) ∈ outside M X W) x y := by
  obtain ⟨L,q,sync,steps⟩ := h
  let R := fun p q => Together M (Subtype.val : ↥X → Q) (insert [] W) p q ∨
    (p,q) ∈ outside M X W
  have go (p r : Q) (eq : M.evalFrom p L.flatten = M.evalFrom r L.flatten)
      (hr : R p r) : Route M A R p r := by
    clear sync
    induction L generalizing p r with
    | nil =>
      simp at eq
      rw [eq]
      exact Route.done _
    | cons l L ih =>
      obtain ⟨len,u,hu,sub⟩ := steps l (by simp)
      refine Route.step _ _ l len hr (ih (fun w hw => steps w (List.mem_cons_of_mem _ hw)) _ _ ?_ ?_)
      · simpa only [List.flatten_cons,DFA.evalFrom_of_append] using eq
      have lift (p : Q) : M.evalFrom p l ∈ run M X u ∨ M.evalFrom p l ∈ holes M X W := by
        by_cases hx : M.evalFrom p l ∈ run M X u
        · exact Or.inl hx
        exact Or.inr (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr
          ⟨sub (mem_image_of_mem _ (mem_univ p)),hx⟩⟩)
      rcases lift p with hp | hp
      · rcases lift r with hr | hr
        · obtain ⟨i,hi,ei⟩ := mem_image.mp hp
          obtain ⟨k,hk,ek⟩ := mem_image.mp hr
          exact Or.inl ⟨u,mem_insert_of_mem hu,⟨i,hi⟩,⟨k,hk⟩,ei,ek⟩
        · exact Or.inr (mem_union_right _ (mem_product.mpr ⟨mem_univ _,hr⟩))
      · exact Or.inr (mem_union_left _ (mem_product.mpr ⟨hp,mem_univ _⟩))
  exact go x y ((sync x).trans (sync y).symm) (Or.inl ⟨[],mem_insert_self ..,x,y,rfl,rfl⟩)

/-- Pick a pair that does not merge within H letters and apply the counting argument along its path alone. -/
theorem limit (h : Blocks M A W) (short : ∀ u ∈ W, u.length+H ≤ T)
    (ht : H ≤ T) (sparse : ∀ x, (graph M (Subtype.val : ↥X → Q) T x).card ≤ d)
    (large : d+1 < X.card) :
    H < ((W.card+1)*X.card*d+2*Fintype.card Q*(holes M X W).card+1)*A := by
  have card := Fintype.card_coe X
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < X.card by omega)
  let x : ↥X := ⟨p,hp⟩
  have ex : ∃ y : ↥X, ¬ Merges M H x.val y.val := by
    by_contra! all
    have sub : univ.erase x ⊆ graph M (Subtype.val : ↥X → Q) T x := by
      intro y hy
      exact mem_graph.mpr ⟨(mem_erase.mp hy).1,(all y).mono ht⟩
    have small := (card_le_card sub).trans (sparse x)
    rw [card_erase_of_mem (mem_univ _),card_univ,card] at small
    omega
  obtain ⟨y,hard⟩ := ex
  by_contra! le
  have bound := escape (h.route x y) hard le (fun u hu => by
    rcases mem_insert.mp hu with rfl | hu
    · simpa
    · exact short u hu) sparse
  rw [card] at bound
  exact Nat.not_succ_le_self _ (bound.trans (Nat.add_le_add
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right X.card (card_insert_le [] W))) outside_le))

/-- K bounds the segment length, the number of images, and the word-length
    coefficient for realizing them. Rank differences are summed across images
    first to avoid error proportional to their count. -/
def Narrow (M : DFA α Q) (p K : ℕ) :=
  ∃ A : ℕ, ∃ W : Finset (List α), A ≤ K ∧ W.card+1 ≤ K ∧
    (∀ u ∈ W, u.length ≤ K*Fintype.card Q) ∧ Blocks M A W ∧
    ∀ z : List α, K*z.length ≤ Fintype.card Q^2 → p*A*excess M W z ≤ Fintype.card Q

theorem holes_bound {v : List α} {p : ℕ} (short : ∀ u ∈ W, u.length ≤ K*Fintype.card Q)
    (small : ∀ z : List α, K*z.length ≤ Fintype.card Q^2 →
      p*A*excess M W z ≤ Fintype.card Q)
    (time : K*(v.length+K*Fintype.card Q) ≤ Fintype.card Q^2) :
    p*A*(holes M (states M v) W).card ≤ Fintype.card Q := by
  obtain ⟨z,best⟩ := minimum M (v.length+K*Fintype.card Q)
  apply le_trans _ (small z ((Nat.mul_le_mul_left _ best.short).trans time))
  apply Nat.mul_le_mul_left
  apply holes_le.trans
  apply sum_le_sum
  intro u hu
  refine Nat.sub_le_sub_left ?_ _
  unfold states
  rw [← run_append]
  exact best.low _ (by rw [List.length_append]; exact Nat.add_le_add_left (short _ hu) _)

private theorem room (ha : 0 < a) (scale : 8*a*K^2 ≤ b)
    (early : b*(n+T) ≤ n^2) :
    K*(T+K*n) ≤ n^2 ∧ K*n+n^2/(2*a) ≤ n^2/a := by
  have k2 : K ≤ K^2 := Nat.le_self_pow (by decide) K
  have k2b : K^2 ≤ b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*a)).trans scale
  have ak : 2*a*K ≤ b :=
    (Nat.mul_le_mul (by omega : 2*a ≤ 8*a) k2).trans scale
  constructor
  · linarith only [early,Nat.mul_le_mul_right T (k2.trans k2b),Nat.mul_le_mul_right n k2b]
  · apply (Nat.le_div_iff_mul_le ha).mpr
    linarith only [Nat.mul_le_mul_right n ak,
      (Nat.mul_le_mul_left b (Nat.le_add_right n T)).trans early,Nat.mul_div_le (n^2) (2*a)]

private theorem price {m e : ℕ} (ha : 0 < a) (large : b ≤ n) (scale : 8*a*K^2 ≤ b)
    (ka : A ≤ K) (many : m ≤ n) (count : d ≤ K) (few : 8*a*A*e ≤ n) :
    (d*m*(n/b)+2*n*e+1)*A ≤ n^2/(2*a) := by
  have w : 8*a*K^2*(n*(n/b)) ≤ n^2 :=
    (Nat.mul_le_mul_right _ scale).trans (by linarith only [Nat.mul_le_mul_left n (Nat.mul_div_le n b)])
  have v : d*m*(n/b)*A ≤ K*n*(n/b)*K :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul count many)) ka
  have base : 8*a*A ≤ n^2 := (Nat.mul_le_mul_left _
    (ka.trans (Nat.le_self_pow (by decide) K))).trans
    (scale.trans (large.trans (Nat.le_self_pow (by decide) n)))
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*a)).mpr
  linarith only [w,Nat.mul_le_mul_left (8*a) v,base,Nat.mul_le_mul_left n few]

/-- Derive a lower bound on the maximum degree at a fixed time from the segment-image condition. -/
theorem dense {t : ℕ} {v : List α} (h : Narrow M (8*a) K)
    (ha : 0 < a) (hk : 0 < K) (scale : 8*a*K^2 ≤ b) (bj : 2*j ≤ b)
    (early : b*(Fintype.card Q+t) ≤ Fintype.card Q^2)
    (len : v.length ≤ t) (many : Fintype.card Q < j*(states M v).card) :
    ∃ x, Fintype.card Q ≤ b*(graph M (Subtype.val : ↥(states M v) → Q)
      (Fintype.card Q^2/a) x).card := by
  obtain ⟨A,W,ka,count,short,blocks,small⟩ := h
  let n := Fintype.card Q
  have hp : 0 < b := lt_of_lt_of_le (by positivity) scale
  have hn : 0 < n := CernyRankClock.card_pos M
  have large : b ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [← sq]
    exact (Nat.mul_le_mul_left b (Nat.le_add_right _ _)).trans early
  obtain ⟨time,second⟩ := room ha scale early
  have few := holes_bound (v := v) short small
    ((Nat.mul_le_mul_left K (Nat.add_le_add_right len _)).trans time)
  have big : n/b+1 < (states M v).card := by
    by_contra! le
    change n < j*(states M v).card at many
    linarith only [many,Nat.mul_le_mul_left j le,bj,large,
      Nat.mul_le_mul_right (n/b) bj,Nat.mul_div_le n b]
  by_contra! low
  have sparse (x : ↥(states M v)) :
      (graph M Subtype.val (n^2/a) x).card ≤ n/b := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact (low x).le
  exact (limit (H := n^2/(2*a)) blocks (fun u hu =>
    (Nat.add_le_add_right (short _ hu) _).trans second)
    ((Nat.le_add_left _ _).trans second) sparse big).not_ge
    (price ha large scale ka (card_le_univ _) count few)

variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

def NarrowFamily : Prop :=
  ∀ p : ℕ, 0 < p → ∃ K N : ℕ, 0 < K ∧
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → Narrow M p K

variable {F}

omit [Fintype Q] [DecidableEq Q] in
theorem subcubic (conn : CernyRankClock.Connected F) (h : NarrowFamily F) :
    Subcubic F := by
  by_contra no
  obtain ⟨j,a,_,ha,fail⟩ := obstruction conn no
  obtain ⟨K,N,hk,ok⟩ := h (8*a) (by positivity)
  let b := 8*a*K^2+2*j
  obtain ⟨c,_,all⟩ := fail b (by unfold b; positivity)
  obtain ⟨α,Q,_,_,M,mem,hs,large,_,t,v,best,_,early,_,rank,sparse⟩ := all N
  obtain ⟨x,d⟩ := dense (ok M mem hs large) ha hk (Nat.le_add_right ..)
    (Nat.le_add_left ..) early best.short rank
  exact (sparse x).not_ge d

/-- If all single-letter images are covered by a few images, the reset word may be partitioned letter by letter. -/
theorem letters (hs : Sync M)
    (cover : ∀ a : α, ∃ u ∈ W, states M [a] ⊆ states M u) :
    Blocks M 1 W := by
  obtain ⟨z,q,eq⟩ := hs
  refine ⟨z.map fun a => [a],q,fun p => ?_,?_⟩
  · have same (w : List α) : (w.map fun a => [a]).flatten = w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    rw [same]
    exact eq _
  intro l hl
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨le_rfl,cover a⟩

/-- Single-letter rank loss may be linear; we measure only the additional reduction by short words. -/
def AfterOne (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop) (D : ℕ) :=
  ∀ p : ℕ, 0 < p → ∃ c N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
      ∃ W : Finset (List α), W.card ≤ D ∧
        (∀ u ∈ W, u.length = 1) ∧ (∀ a : α, ∃ u ∈ W, states M [a] ⊆ states M u) ∧
        ∀ u ∈ W, ∀ z : List α, c*z.length ≤ Fintype.card Q^2 →
          p*((states M u).card - (states M z).card) ≤ Fintype.card Q

omit [Fintype Q] [DecidableEq Q] in
theorem of_letters {D : ℕ} (h : AfterOne F D) : NarrowFamily F := by
  intro p hp
  obtain ⟨c,N,all⟩ := h (p*(D+1)) (by positivity)
  let K := c+D+1
  have hk : 0 < K := Nat.succ_pos _
  refine ⟨K,N,hk,?_⟩
  intro α Q _ _ M mem hs large
  obtain ⟨W,num,lens,cover,small⟩ := all M mem hs large
  refine ⟨1,W,hk,by unfold K; omega,?_,letters hs cover,?_⟩
  · intro u hu
    rw [lens u hu]
    have := CernyRankClock.card_pos M
    exact Nat.mul_pos hk this
  intro z hz
  rw [mul_one]
  have time := (Nat.mul_le_mul_right z.length (show c ≤ K by unfold K; omega)).trans hz
  have sum : p*(D+1)*excess M W z ≤ (D+1)*Fintype.card Q := by
    unfold excess
    rw [Finset.mul_sum]
    exact (sum_le_sum fun u hu => small u hu z time).trans (by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
  linarith only [sum]

omit [Fintype Q] [DecidableEq Q] in
theorem after_one {D : ℕ} (conn : CernyRankClock.Connected F) (h : AfterOne F D) :
    Subcubic F :=
  subcubic conn (of_letters h)

end CernyDomains
