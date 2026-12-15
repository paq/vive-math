module

public import Cerny.Scale

/-!
# First appearance time of a pair and its remaining merge time

At every step along a shortest compressing word, there exists a pair whose appearance time and merge time sum to the shortest compression length.
Forgetting the time and keeping only the merge graph loses this joint condition.
-/

@[expose] public section

namespace CernyFront

open Finset CernyThreshold CernyRanks CernyReturn CernyScale
open scoped Classical

variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (S : Finset Q)

/-- Places two states into the image simultaneously using the same word. -/
def Appears (i : ℕ) (x y : Q) :=
  ∃ u : List α, u.length ≤ i ∧ x ∈ run M S u ∧ y ∈ run M S u

/-- Specifies both the arrival time and the merge time. -/
def Mark (i j : ℕ) (x y : Q) :=
  x ≠ y ∧ Appears M S i x y ∧ Merges M j x y ∧
    (∀ k, Appears M S k x y → i ≤ k) ∧ (∀ k, Merges M k x y → j ≤ k)

def Fast (L : ℕ) := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Merges M L x y

variable {M S} {L i j : ℕ} {x y : Q}

/-- Once a pair appears simultaneously, it suffices to merge it directly. -/
theorem meet (a : Appears M S i x y) (m : Merges M j x y) (ne : x ≠ y) :
    Fast M S (i+j) := by
  obtain ⟨u,le,hx,hy⟩ := a
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact ⟨p,hp,q,hq,fun e => ne (by rw [e]),m.prepend u (by omega)⟩

theorem marks (P : ShortestPath M L x y) (hx : x ∈ S) (hy : y ∈ S)
    (least : ∀ k, Fast M S k → L ≤ k) (i : Fin L) :
    Mark M S i.val (L-i.val) (P.left i) (P.right i) := by
  have eq := P.merge_at i
  have ne := P.distinct i
  obtain ⟨l,r⟩ := P.inside hx hy i
  have a : Appears M S i.val (P.left i) (P.right i) :=
    ⟨P.initial i,(P.length_initial i).le,l,r⟩
  refine ⟨ne,a,eq,?_,?_⟩
  · intro k b
    have := least _ (meet b eq ne)
    omega
  · intro k b
    have := least _ (meet a b ne)
    omega

/-- Sequence witnessing a shortest compression of length L; yields distinct unordered pairs in order of first appearance. -/
theorem line (hs : Sync M) (big : 1 < S.card) :
    ∃ (L : ℕ) (p q : Fin L → Q), Fast M S L ∧ (∀ k, Fast M S k → L ≤ k) ∧
      Function.Injective (fun i => ({p i,q i} : Finset Q)) ∧
      ∀ i, Mark M S i.val (L-i.val) (p i) (q i) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  obtain ⟨w,z,hz⟩ := hs
  have ex : ∃ k, Fast M S k :=
    ⟨w.length,x,hx,y,hy,ne,w,le_rfl,(hz x).trans (hz y).symm⟩
  let L := Nat.find ex
  have least (k : ℕ) (h : Fast M S k) : L ≤ k := Nat.find_min' ex h
  have first : Fast M S L := Nat.find_spec ex
  obtain ⟨p,hp,q,hq,pq,m⟩ := first
  have pos : 0 < L := by
    obtain ⟨u,len,ev⟩ := m
    by_contra! no
    have e : u = [] := List.length_eq_zero_iff.mp (by omega)
    exact pq (by simpa [e] using ev)
  have prev : ¬ Merges M (L-1) p q := fun e =>
    (show L - 1 < L by omega).not_ge (least _ ⟨p,hp,q,hq,pq,e⟩)
  obtain ⟨P⟩ := shortestPath_exists m prev
  exact ⟨L,_,_,⟨p,hp,q,hq,pq,m⟩,least,P.unique,marks P hp hq least⟩

variable [Fintype Q]
local notation "n" => Fintype.card Q

/-- The image of an optimal word obtained at the same price admits a sequence of quadratic length. -/
theorem priced (hs : Sync M) {q : ℕ} {v : List α}
    (h : Opt M q v) (big : 1 < (states M v).card) :
    ∃ (L : ℕ) (p r : Fin L → Q), n^2 ≤ q*L ∧ L ≤ (Fintype.card Q).choose 2 ∧
      Function.Injective (fun i => ({p i,r i} : Finset Q)) ∧
      ∀ i, Mark M (states M v) i.val (L-i.val) (p i) (r i) := by
  obtain ⟨L,p,r,⟨x,hx,y,hy,ne,m⟩,early,inj,ok⟩ := line hs big
  refine ⟨L,p,r,?_,early _ ⟨x,hx,y,hy,ne,CernyFixedDepth.pair_bound M hs x y⟩,inj,ok⟩
  by_contra! lt
  obtain ⟨z,hz,smaller⟩ := drop_of_merge M hx hy ne m
  exact smaller.not_ge (h.hard z ((Nat.mul_le_mul_left _ hz).trans_lt lt))

end CernyFront
