module

public import Cerny.FibreCuts
public import Cerny.Observations

/-!
# Agreement of Test Values on Short Images

An image Y hits every fiber except at most D of them.
Assume each vertex has at most 3D edges into Y whose projections are not edges of Γ.
If the test graph has a large part with a cut lower bound, the test value in that part
is uniquely determined on Y and realized by linearly many distinct vertices.
-/

@[expose] public section

namespace CernyConsensus

open Finset CernyFibreCuts CernyBlockCount CernyDenseCuts CernyRanks CernyObservations
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
variable {π : Q → X} {G : Q → Finset Q} {Γ : X → Finset X}
variable {U : Finset (Test X Q)} {Y : Finset Q} {P A D K : ℕ}

def extra (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X) (q : Q) :=
  (G q).filter fun r => π r ∉ Γ (π q)

structure Thin (π : Q → X) (G : Q → Finset Q) (Γ : X → Finset X)
    (Y : Finset Q) (D : ℕ) : Prop where
  miss : (Y.image π)ᶜ.card ≤ D
  row : ∀ q ∈ Y, (extra π G Γ q ∩ Y).card ≤ 3*D

def reads (π : Q → X) (U : Finset (Test X Q)) (b : Bool) :=
  univ.filter fun q => ∃ u ∈ U, π q = u.1 ∧ value u q = b

private def seen (π : Q → X) (U : Finset (Test X Q)) (Y : Finset Q) (b : Bool) :=
  U.filter fun u => ∃ q ∈ Y, π q = u.1 ∧ value u q = b

private theorem conflict (sub : U ⊆ family π P) (h : Thin π G Γ Y D)
    (expand : Expands (links π P G Γ) U A)
    (large : A*(4*D*2^P+A*(4*D*2^P))+1 < U.card)
    {a b : Bool} (ha : (seen π U Y a).Nonempty) (hb : (seen π U Y b).Nonempty)
    (diff : a ≠ b) : False := by
  let L := links π P G Γ
  let W := seen π U Y a
  have incl : W ⊆ U := filter_subset _ _
  have paired (u v : Test X Q) (e : v ∈ L u) (q : Q) (hq : π q = u.1)
      (r : Q) (hr : π r = v.1) (ne : value u q ≠ value v r) :
      r ∈ extra π G Γ q := by
    obtain ⟨_,_,g,_,all⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨all q (mem_block.mpr hq) r (mem_block.mpr hr) ne,by rw [hq,hr]; exact g⟩
  obtain ⟨z,hz⟩ := hb
  obtain ⟨zu,q,qy,hq,eq⟩ := mem_filter.mp hz
  apply expand.exclude large incl ha _ zu
  · have c : ∀ v ∈ L z ∩ W, v.1 ∈ (extra π G Γ q ∩ Y).image π := by
      intro v hv
      obtain ⟨e,hv⟩ := mem_inter.mp hv
      obtain ⟨_,r,ry,hr,er⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨r,mem_inter.mpr ⟨paired _ _ e q hq r hr
        (by rw [eq,er]; exact diff.symm),ry⟩,hr⟩
    exact (cover ((inter_subset_right.trans incl).trans sub) c).trans
      (Nat.mul_le_mul_right _ (card_image_le.trans ((h.row q qy).trans (by omega))))
  · intro u hu
    obtain ⟨_,p,py,hp,ep⟩ := mem_filter.mp hu
    have c : ∀ v ∈ L u ∩ (U \ W),
        v.1 ∈ (Y.image π)ᶜ ∪ (extra π G Γ p ∩ Y).image π := by
      intro v hv
      obtain ⟨e,hv⟩ := mem_inter.mp hv
      obtain ⟨vu,away⟩ := mem_sdiff.mp hv
      by_cases hit : v.1 ∈ Y.image π
      · obtain ⟨r,ry,hr⟩ := mem_image.mp hit
        have ne : value u p ≠ value v r :=
          fun he => away (mem_filter.mpr ⟨vu,r,ry,hr,he.symm.trans ep⟩)
        exact mem_union_right _ (mem_image.mpr
          ⟨r,mem_inter.mpr ⟨paired _ _ e p hp r hr ne,ry⟩,hr⟩)
      · exact mem_union_left _ (mem_compl.mpr hit)
    apply (cover ((inter_subset_right.trans sdiff_subset).trans sub) c).trans
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      ((Nat.add_le_add h.miss (card_image_le.trans (h.row p py))).trans (by omega)))

theorem consensus (sub : U ⊆ family π P) (h : Thin π G Γ Y D)
    (expand : Expands (links π P G Γ) U A)
    (large : A*(4*D*2^P+A*(4*D*2^P))+1 < U.card)
    (wide : (D+K)*2^P < U.card) :
    ∃ b, K+1 ≤ (Y ∩ reads π U b).card ∧ ∀ a, b ≠ a → Disjoint Y (reads π U a) := by
  have non : ∃ b, (seen π U Y b).Nonempty := by
    by_contra none
    have c (u : Test X Q) (hu : u ∈ U) : u.1 ∈ (Y.image π)ᶜ := by
      apply mem_compl.mpr
      intro t
      obtain ⟨q,hq,e⟩ := mem_image.mp t
      exact none ⟨value u q,u,mem_filter.mpr ⟨hu,q,hq,e,rfl⟩⟩
    exact wide.not_ge ((cover sub c).trans (Nat.mul_le_mul_right _ (h.miss.trans (by omega))))
  obtain ⟨b,hb⟩ := non
  have same (u : Test X Q) (hu : u ∈ U) (q : Q) (hq : q ∈ Y) (e : π q = u.1) :
      b = value u q :=
    by_contra (conflict sub h expand large hb ⟨u,mem_filter.mpr ⟨hu,q,hq,e,rfl⟩⟩)
  refine ⟨b,?_,?_⟩
  · have c (u : Test X Q) (hu : u ∈ U) :
        u.1 ∈ (Y.image π)ᶜ ∪ (Y ∩ reads π U b).image π := by
      by_cases hit : u.1 ∈ Y.image π
      · obtain ⟨q,hq,e⟩ := mem_image.mp hit
        exact mem_union_right _ (mem_image.mpr ⟨q,mem_inter.mpr ⟨hq,mem_filter.mpr
          ⟨mem_univ _,u,hu,e,(same u hu q hq e).symm⟩⟩,e⟩)
      · exact mem_union_left _ (mem_compl.mpr hit)
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro he
    exact wide.not_ge ((cover sub c).trans (Nat.mul_le_mul_right _
      ((card_union_le _ _).trans (Nat.add_le_add h.miss (card_image_le.trans he)))))
  · intro a ne
    apply disjoint_left.mpr
    intro q hq t
    obtain ⟨_,u,hu,e,g⟩ := mem_filter.mp t
    exact ne ((same u hu q hq e).trans g)

variable {M : DFA α Q} {W : Finset Q} {B N R : ℕ}

theorem impossible (sub : U ⊆ family π P)
    (expand : Expands (links π P G Γ) U A) (positive : 0 < edges (links π P G Γ) U U)
    (large : A*(4*D*2^P+A*(4*D*2^P))+1 < U.card)
    (wide : (D+K)*2^P < U.card) (big : Fintype.card Q < (B+1)*(K+1))
    (hr : 2^B < R) (hn : 2^B * Fintype.card Q < N)
    (thin : ∀ w : List α, w.length ≤ N+R → Thin π G Γ (run M W w) D)
    (trace : ∀ q r, r ∈ G q → ∃ w, q ∈ run M W w ∧ r ∈ run M W w) : False := by
  choose! f many only using fun w hw => consensus sub (thin w hw) expand large wide
  have clear : Clear M W (reads π U) f (K+1) (N+R) := ⟨many,only⟩
  have ex : ∃ u ∈ U, (links π P G Γ u ∩ U).Nonempty := by
    by_contra! no
    have zero : edges (links π P G Γ) U U = 0 := by
      apply sum_eq_zero
      intro u hu
      exact card_eq_zero.mpr (by simpa using no u hu)
    omega
  obtain ⟨u,hu,v,hv⟩ := ex
  obtain ⟨e,hv⟩ := mem_inter.mp hv
  obtain ⟨_,_,_,⟨q,hq,r,hr',ne⟩,all⟩ := mem_filter.mp e
  obtain ⟨w,qy,ry⟩ := trace q r (all q hq r hr' ne)
  obtain ⟨b,same⟩ := propagate clear big hr hn w
  have l : b = value u q := same q qy _ (mem_filter.mpr ⟨mem_univ _,u,hu,mem_block.mp hq,rfl⟩)
  have r : b = value v r := same r ry _ (mem_filter.mpr ⟨mem_univ _,v,hv,mem_block.mp hr',rfl⟩)
  exact ne (l.symm.trans r)

def factor (P : ℕ) : ℕ := 2 * (2^P)^2 * P^2
def depth (P : ℕ) : ℕ := 2 * factor P * 2^P

structure Scale (P n D N R : ℕ) : Prop where
  pos : 0 < P
  missing : depth P * D ≤ n
  cuts : factor P * (factor P*(4*D*2^P+factor P*(4*D*2^P))+1) ≤ n
  suffix : 2^depth P < R
  initial : 2^depth P * n < N

private theorem width {n u : ℕ} (s : Scale P n D N R) (big : n < factor P * u) :
    (D + n / depth P) * 2^P < u := by
  have h := Nat.add_le_add s.missing (Nat.mul_div_le n (depth P))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*factor P))
  unfold depth at *
  linarith only [h,big]

theorem sparse (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (symX : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y)
    (s : Scale P (Fintype.card Q) D N R)
    (thin : ∀ w : List α, w.length ≤ N+R → Thin π G Γ (run M W w) D)
    (trace : ∀ q r, r ∈ G q → ∃ w, q ∈ run M W w ∧ r ∈ run M W w) :
    P^2 * edges (links π P G Γ) (family π P) (family π P) ≤ Fintype.card Q^2 := by
  let n := Fintype.card Q
  let V := family π P
  let H := links π P G Γ
  have top : V.card ≤ n * 2^P := by
    have h := checks_bound π P univ
    rw [card_univ] at h
    exact h.trans (Nat.mul_le_mul_right _ (Fintype.card_le_of_surjective π onto))
  have nn : n ≤ n * 2^P := Nat.le_mul_of_pos_right n (by positivity)
  apply le_of_not_gt
  intro high
  have dense : V.card^2 + n*V.card < factor P * edges H V V := by
    have l := Nat.pow_le_pow_left top 2
    have r := Nat.mul_le_mul nn top
    have e : n^2 < P^2*edges H V V := high
    unfold factor
    linarith only [l,r,Nat.mul_lt_mul_of_pos_left e (by positivity : 0 < (2^P)^2)]
  obtain ⟨U,sub,card,expand,edge⟩ := extract (symmetric π P symm symX) dense
  have big : n < (depth P+1)*(n / depth P + 1) := by
    have p := s.pos
    exact (Nat.lt_mul_div_succ n (by unfold depth factor; positivity : 0 < depth P)).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact impossible sub expand edge (lt_of_mul_lt_mul_left (s.cuts.trans_lt card) (Nat.zero_le _))
    (width s card) big s.suffix s.initial thin trace

end CernyConsensus
