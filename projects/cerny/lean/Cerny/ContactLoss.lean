module

public import Cerny.Survival

/-!
# Counting mergeable and avoidable states in the same core

Choose a word minimizing its length plus a constant multiple of its rank.
We use both its immediate image and the inputs whose preimage just before it is a singleton.
-/

@[expose] public section

namespace CernyContactLoss

open Finset CernyRanks
open scoped Classical

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] {M : DFA α Q}
variable {v w u : List α} {A B S T : Finset Q} {k : ℕ}

local notation "N" => Fintype.card Q

def score (M : DFA α Q) (w : List α) := 200*w.length + 21*N^2*(states M w).card

def Best (M : DFA α Q) (w : List α) := ∀ u, score M w ≤ score M u

theorem exists_best (M : DFA α Q) : ∃ w, Best M w := by
  let P (i : ℕ) := ∃ w : List α, score M w = i
  have ex : ∃ i, P i := ⟨_,[],rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec ex
  exact ⟨w,fun u => hw.le.trans (Nat.find_min' ex ⟨u,rfl⟩)⟩

theorem Best.insert (f : Best M w) (l z : List α) :
    21*N^2*((states M w).card-(states M (l++w++z)).card) ≤ 200*(l.length+z.length) := by
  have h := f (l++w++z)
  simp only [score,List.length_append] at h
  rw [Nat.mul_sub]
  omega

theorem Best.keep (f : Best M w) (l z : List α) (fit : 200*(l.length+z.length) < 21*N^2) :
    (states M (l++w++z)).card = (states M w).card := by
  have le : (states M (l++w++z)).card ≤ (states M w).card := by
    rw [states,run_append,run_append]
    exact (run_le M _ z).trans (card_le_card (image_subset_image (subset_univ _)))
  by_contra ne
  have ge : 1 ≤ (states M w).card-(states M (l++w++z)).card := by omega
  have low := Nat.mul_le_mul_left (21*N^2) ge
  rw [Nat.mul_one] at low
  exact fit.not_ge (low.trans (f.insert l z))

omit [Fintype Q] in
theorem loss_mono (M : DFA α Q) (u : List α) (sub : S ⊆ T) :
    S.card - (run M S u).card ≤ T.card - (run M T u).card := by
  have h := card_union_le (run M S u) (run M (T \ S) u)
  rw [run,run,← image_union,union_sdiff_of_subset sub] at h
  have b := run_le M (T \ S) u
  have d := card_sdiff_add_card_eq_card sub
  unfold run at *
  omega

/-- B is the set of inputs whose image under w is shared with no other state in S. -/
def single (M : DFA α Q) (S : Finset Q) (w : List α) :=
  S.filter fun x => ∀ y ∈ S, M.evalFrom y w = M.evalFrom x w → y = x

theorem single_many (M : DFA α Q) (S : Finset Q) (w : List α) :
    2*(run M S w).card ≤ S.card + (single M S w).card := by
  let F := fun x => M.evalFrom x w
  let L := run M S w
  let P := single M S w
  have point (y : Q) (hy : y ∈ L) :
      2 ≤ (S.filter fun x => F x = y).card + (P.filter fun x => F x = y).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have mem : x ∈ S.filter (fun z => F z = F x) := mem_filter.mpr ⟨hx,rfl⟩
    by_cases ok : ∀ z ∈ S, F z = F x → z = x
    · have hp : x ∈ P.filter (fun z => F z = F x) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hx,ok⟩,rfl⟩
      exact Nat.add_le_add (card_pos.mpr ⟨x,mem⟩) (card_pos.mpr ⟨x,hp⟩)
    push Not at ok
    obtain ⟨z,hz,hf,ne⟩ := ok
    have two := one_lt_card.mpr ⟨z,mem_filter.mpr ⟨hz,hf⟩,x,mem,ne⟩
    exact two.trans_le (Nat.le_add_right _ _)
  have l := sum_le_sum point
  have sub : P ⊆ S := filter_subset _ _
  rw [sum_const,smul_eq_mul,sum_add_distrib,
    ← card_eq_sum_card_fiberwise (s := S) (t := L) (f := F) (fun x hx => mem_image_of_mem _ hx),
    ← card_eq_sum_card_fiberwise (s := P) (t := L) (f := F) (fun x hx => mem_image_of_mem _ (sub hx)),
    mul_comm] at l
  exact l

theorem single_hits (M : DFA α Q) (w : List α) (sub : T ⊆ S) :
    (single M S w \ T).card ≤ (run M S w).card - (run M T w).card := by
  let P := single M S w \ T
  let F := fun x => M.evalFrom x w
  have one (x : Q) (hx : x ∈ P) := (mem_filter.mp (mem_sdiff.mp hx).1)
  have inj : Set.InjOn F ↑P := by
    intro x hx y hy he
    exact (one y hy).2 x (one x hx).1 he
  have le : P.image F ⊆ run M S w \ run M T w := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (one x hx).1,?_⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := mem_image.mp mem
    exact (mem_sdiff.mp hx).2 (((one x hx).2 y (sub hy) eq) ▸ hy)
  have b := card_le_card le
  have rt : run M T w ⊆ run M S w := image_subset_image sub
  rw [card_image_iff.mpr inj,card_sdiff_of_subset rt] at b
  exact b

/-- For every word, bounds both the number of merges on U and the number of states of U missing upon returning to the core.
In these conditions, U is fixed before the word is specified. -/
structure Persistent (M : DFA α Q) (v : List α) (U : Finset Q) : Prop where
  sub : U ⊆ states M v
  collapse : ∀ u, 21*N^2*(U.card-(run M U u).card) ≤ 200*(v.length+u.length)
  missing : ∀ u, 21*N^2*(U \ states M (v++u++v)).card ≤ 200*(2*v.length+u.length)

theorem Best.common (opt : Best M w) (early : 200*v.length < 21*N^2) :
    ∃ U, Persistent M v U ∧ 3*(states M w).card ≤ U.card + 2*(states M v).card := by
  let A := states M (w++v)
  let X := states M v
  let B := single M X w
  let U := A ∩ B
  have sub : A ⊆ X := by
    unfold A X states
    rw [run_append]
    exact image_subset_image (subset_univ _)
  have small : B ⊆ X := filter_subset _ _
  have a : A.card = (states M w).card := by
    simpa [A] using opt.keep [] v (by simpa)
  have r : (run M X w).card = (states M w).card := by
    rw [show run M X w = states M (v++w) from (run_append M _ _ _).symm]
    simpa using opt.keep v [] (by simpa)
  refine ⟨U,⟨inter_subset_left.trans sub,?_,?_⟩,?_⟩
  · intro u
    apply (Nat.mul_le_mul_left (21*N^2) (loss_mono M u (show U ⊆ A from inter_subset_left))).trans
    have eq : run M A u = states M (w++(v++u)) := by
      rw [← List.append_assoc,states,run_append]
      rfl
    rw [a,eq]
    simpa using opt.insert [] (v++u)
  · intro u
    let Z := states M (v++u++v)
    have zx : Z ⊆ X := by
      unfold Z X states
      rw [run_append]
      exact image_subset_image (subset_univ _)
    have le : (U \ Z).card ≤ (B \ Z).card :=
      card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl Z))
    have lim := le.trans (single_hits M w zx)
    rw [r,show run M Z w = states M (v++u++v++w) from (run_append M _ _ _).symm] at lim
    apply (Nat.mul_le_mul_left (21*N^2) lim).trans
    have l := opt.insert (v++u++v) []
    simp only [List.length_append,List.length_nil,add_zero,List.append_nil] at l
    rw [show 2*v.length+u.length = v.length+u.length+v.length by omega]
    exact l
  have b : 2*(states M w).card ≤ X.card + B.card := r ▸ single_many M X w
  have le := card_le_card (union_subset sub small)
  have t := card_union_add_card_inter A B
  change _ ≤ (A ∩ B).card + 2*X.card
  omega

theorem Persistent.bounds (p : Persistent M v S) (tiny : 1000*v.length ≤ N^2)
    (short : 2*u.length ≤ N^2) :
    S.card ≤ (run M S u).card + 4 ∧ (S \ states M (v++u++v)).card ≤ 4 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have lim (d : ℕ) (b : 21*N^2*d ≤ 200*(2*v.length+u.length)) : d ≤ 4 := by
    by_contra! high
    have h := Nat.mul_le_mul_left (21*N^2) (show 5 ≤ d by omega)
    have pos : 0 < N^2 := pow_pos np _
    omega
  have a := lim _ ((p.collapse u).trans (by omega))
  exact ⟨by omega,lim _ (p.missing u)⟩

theorem Persistent.early (p : Persistent M v S) (tiny : 1000*v.length ≤ N^2)
    (short : 10*u.length ≤ N^2) :
    (run M S u).card = S.card ∧ S ⊆ states M (v++u++v) := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have lim (d : ℕ) (b : 21*N^2*d ≤ 200*(2*v.length+u.length)) : d = 0 := by
    by_contra! high
    have h := Nat.mul_le_mul_left (21*N^2) (show 1 ≤ d by omega)
    have pos : 0 < N^2 := pow_pos np _
    omega
  have a := lim _ ((p.collapse u).trans (by omega))
  have le := run_le M S u
  exact ⟨by omega,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (lim _ (p.missing u)))⟩

/-- Ordered pairs of distinct states merged by the word. -/
def pairs (M : DFA α Q) (S : Finset Q) (u : List α) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ M.evalFrom p.1 u = M.evalFrom p.2 u

omit [Fintype Q] in
theorem pair_count (M : DFA α Q) (S : Finset Q) (u : List α)
    (drop : S.card ≤ (run M S u).card + k) :
    (pairs M S u).card ≤ k*(k+1) := by
  let F := fun x => M.evalFrom x u
  let L := run M S u
  let B := fun y => S.filter fun x => F x = y
  have pos (y : Q) (hy : y ∈ L) : 1 ≤ (B y).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have whole : (∑ y ∈ L, (B y).card) = S.card :=
    (card_eq_sum_card_fiberwise (f := F) (s := S) (t := L) (fun x hx => mem_image_of_mem _ hx)).symm
  have loss : (∑ y ∈ L, ((B y).card - 1)) ≤ k := by
    have eq := sum_congr (s₁ := L) (s₂ := L) rfl fun y hy => Nat.sub_add_cancel (pos y hy)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,whole] at eq
    change S.card ≤ L.card + k at drop
    omega
  let G := fun p : Q × Q => F p.1
  have hit (p : Q × Q) (hp : p ∈ pairs M S u) : G p ∈ L :=
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
  have step (y : Q) (hy : y ∈ L) :
      ((pairs M S u).filter fun p => G p = y).card ≤ ((B y).card - 1)*(k+1) := by
    have bound := (single_le_sum (f := fun y => (B y).card - 1)
      (fun _ _ => Nat.zero_le _) hy).trans loss
    have sub : ((pairs M S u).filter fun p => G p = y) ⊆ (B y).offDiag := by
      intro p hp
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      obtain ⟨m,ne,f⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem_product.mp m
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨a,eq⟩,mem_filter.mpr ⟨b,f.symm.trans eq⟩,ne⟩
    apply (card_le_card sub).trans
    rw [offDiag_card,show (B y).card*(B y).card-(B y).card = ((B y).card-1)*(B y).card by
      rw [Nat.sub_mul,one_mul]]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [card_eq_sum_card_fiberwise hit]
  exact (sum_le_sum step).trans (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ loss)

theorem Persistent.half (p : Persistent M v S) (tiny : 1000*v.length ≤ N^2)
    (short : 2*u.length ≤ N^2) : (pairs M S u).card ≤ 20 :=
  pair_count M S u (p.bounds tiny short).1

theorem Persistent.fifth (p : Persistent M v S) (tiny : 1000*v.length ≤ N^2)
    (short : 5*u.length ≤ N^2) : (pairs M S u).card ≤ 2 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  apply pair_count (k := 1)
  by_contra! high
  have h := Nat.mul_le_mul_left (21*N^2) (show 2 ≤ S.card - (run M S u).card by omega)
  have pos : 0 < N^2 := pow_pos np _
  have t := p.collapse u
  omega

/-- Supply a merging word of length at most n²/2 for each pair. The number of distinct words
must be at least the number of ordered pairs divided by 20. -/
theorem Persistent.cover {I : Type*} [Fintype I] (p : Persistent M v S) (tiny : 1000*v.length ≤ N^2)
    (W : I → List α) (short : ∀ i, 2*(W i).length ≤ N^2)
    (all : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, M.evalFrom x (W i) = M.evalFrom y (W i)) :
    S.card*(S.card-1) ≤ 20*Fintype.card I := by
  classical
  have sub : S.offDiag ⊆ univ.biUnion (fun i => pairs M S (W i)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨i,eq⟩ := all x hx y hy ne
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne,eq⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun i _ => p.half tiny (short i)))
  simpa only [Nat.mul_sub,mul_one,offDiag_card,sum_const,card_univ,smul_eq_mul,mul_comm] using bound

end CernyContactLoss
