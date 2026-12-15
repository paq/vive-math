module

public import Cerny.Expansion
public import Cerny.LinkPacking

/-!
# Edge Counts Between Two Sets and Maximization

Weight each vertex by r with total mass at most 1, and consider two sets of mass at least a.
When edges between them are too few, maximizing with a quadratic penalty yields a pair
strictly away from both constraints, which is compared with short-word images via intersections and unions.
-/

@[expose] public section

namespace CernyLinkExtrema

open Finset CernyExpansion

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : V → Finset V} {r p e ρ a : ℚ} {A B C D : Finset V} {f g : V → V}

structure Data (G : V → Finset V) (r p e ρ a : ℚ) : Prop where
  pos : 0 < r
  unit : 2*r ≤ ρ
  total : mass r (univ : Finset V) ≤ 1
  sym : ∀ x y, y ∈ G x ↔ x ∈ G y
  degree : ∀ x, p ≤ mass r (G x)
  limit : p ≤ mass r (univ : Finset V)
  ge : 0 ≤ a
  le : a ≤ p
  small : ρ ≤ 1
  error : 0 ≤ e
  cost : 100*e ≤ ρ^3

def value (G : V → Finset V) (r ρ a : ℚ) (A B : Finset V) : ℚ :=
  a * (mass r A + mass r B) + ρ * (mass r A ^ 2 + mass r B ^ 2) - links r G A B

def Best (G : V → Finset V) (r ρ a : ℚ) (A B : Finset V) : Prop :=
  ∀ C D : Finset V, a ≤ mass r C → a ≤ mass r D → value G r ρ a C D ≤ value G r ρ a A B

structure Large (G : V → Finset V) (r ρ a : ℚ) (A B : Finset V) : Prop where
  best : Best G r ρ a A B
  left : a + 6*ρ ≤ mass r A
  right : a + 6*ρ ≤ mass r B

omit [Fintype V] in
theorem Large.flip (h : Large G r ρ a A B) (sym : ∀ x y, y ∈ G x ↔ x ∈ G y) :
    Large G r ρ a B A := by
  refine ⟨fun C D hc hd => ?_, h.right, h.left⟩
  have t := h.best D C hd hc
  unfold value at *
  rw [links_flip sym D C, links_flip sym A B] at t
  linarith only [t]

omit [DecidableEq V] in
theorem Data.rho (h : Data G r p e ρ a) : 0 < ρ := by linarith only [h.pos,h.unit]

omit [DecidableEq V] in
theorem Data.small_e (h : Data G r p e ρ a) : 100*e ≤ ρ := by
  have h2 : ρ^2 ≤ ρ := by nlinarith only [h.rho, h.small]
  exact h.cost.trans (by nlinarith only [h2, h.rho, h.small])

omit [DecidableEq V] in
theorem Data.max (h : Data G r p e ρ a) (U : Finset V) : mass r U ≤ 1 :=
  (mass_mono h.pos.le (subset_univ U)).trans h.total

omit [DecidableEq V] in
theorem Data.one (h : Data G r p e ρ a) : a ≤ 1 := h.le.trans (h.limit.trans h.total)

private theorem boundary {u v μ : ℚ} (ha : 0 ≤ a) (hu : a ≤ u) (hv : a ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hm : μ ≤ 1) (hp : a ≤ p) (hr : 0 < ρ)
    (big : a*(μ+a-p) + 16*ρ < a*(u+v) + ρ*(u^2+v^2) - u*(p+v-μ)) :
    a + 6*ρ ≤ u := by
  have uu : u^2 ≤ 1 := by nlinarith
  have vv : v^2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left (show a+μ-p-v ≤ 1 by linarith) (sub_nonneg.mpr hu)
  linarith only [big,h,hr,mul_le_mul_of_nonneg_left (add_le_add uu vv) hr.le]

theorem Data.away (h : Data G r p e ρ a) (ha : a ≤ mass r A) (hb : a ≤ mass r B)
    (big : a*(mass r (univ : Finset V)+a-p) + 16*ρ < value G r ρ a A B) :
    a + 6*ρ ≤ mass r A := by
  have low : mass r A * (p+mass r B-mass r (univ : Finset V)) ≤ links r G A B := by
    apply links_lower h.pos.le
    intro x _
    linarith only [h.degree x, mass_union r (G x) B,
      mass_mono h.pos.le (subset_univ (G x ∪ B))]
  exact boundary h.ge ha hb (h.max A) (h.max B) h.total h.le h.rho
    (by unfold value at big; linarith only [big,low])

theorem Data.choose (h : Data G r p e ρ a) (ha : a ≤ mass r A) (hb : a ≤ mass r B)
    (fail : links r G A B + 16*ρ <
      a*(mass r A + mass r B + p - mass r (univ : Finset V) - a)) :
    ∃ C D, Large G r ρ a C D ∧
      a*(mass r (univ : Finset V)+a-p) + 16*ρ < value G r ρ a C D := by
  classical
  let pairs := (univ : Finset (Finset V × Finset V)).filter fun t =>
    a ≤ mass r t.1 ∧ a ≤ mass r t.2
  have hp : (A,B) ∈ pairs := mem_filter.mpr ⟨mem_univ _, ha, hb⟩
  obtain ⟨⟨C,D⟩, hm, hs⟩ := exists_max_image pairs
    (fun t => value G r ρ a t.1 t.2) ⟨_, hp⟩
  obtain ⟨hc, hd⟩ := (mem_filter.mp hm).2
  have best : Best G r ρ a C D := fun S T hS hT =>
    hs (S,T) (mem_filter.mpr ⟨mem_univ _, hS, hT⟩)
  have big : a*(mass r (univ : Finset V)+a-p) + 16*ρ < value G r ρ a C D := by
    apply lt_of_lt_of_le _ (best A B ha hb)
    unfold value
    linarith only [fail, mul_nonneg h.rho.le (add_nonneg (sq_nonneg (mass r A)) (sq_nonneg (mass r B)))]
  refine ⟨C, D, ⟨best, h.away hc hd big, h.away hd hc ?_⟩, big⟩
  unfold value at *
  rw [links_flip h.sym C D] at big
  linarith only [big]

theorem Data.moved (h : Data G r p e ρ a) (nf : Nearly G r e f)
    (ha : a + 6*ρ ≤ mass r A) : a + 5*ρ ≤ mass r (A.image f) := by
  linarith only [ha, nf.loss A, h.small_e, h.error]

theorem Data.image (h : Data G r p e ρ a) (nf : Nearly G r e f) (A B : Finset V) :
    value G r ρ a A B ≤ value G r ρ a (A.image f) (B.image f) + 7*e := by
  have unit (S : Finset V) :
      a*mass r S + ρ*mass r S^2 ≤ a*mass r (S.image f) + ρ*mass r (S.image f)^2 + 3*e := by
    have dec : mass r S - mass r (S.image f) ≤ e := by linarith only [nf.loss S]
    have quad : mass r S ^ 2 - mass r (S.image f) ^ 2 ≤ 2*e := by
      have H := mul_le_mul dec (show mass r S + mass r (S.image f) ≤ 2 by
        linarith only [h.max S,h.max (S.image f)])
        (add_nonneg (mass_nonneg h.pos.le S) (mass_nonneg h.pos.le _)) h.error
      linarith only [H]
    linarith only [mul_le_mul_of_nonneg_left dec h.ge, mul_le_mul_of_nonneg_right h.one h.error,
      mul_le_mul_of_nonneg_left quad h.rho.le, mul_le_mul_of_nonneg_right h.small h.error]
  unfold value
  linarith only [unit A,unit B,links_image h.pos.le f A B (fun x => nf.row x B),
    mul_le_mul_of_nonneg_right (h.max A) h.error]

omit [Fintype V] in
private theorem gain (r : ℚ) (A C : Finset V) :
    mass r (A ∪ C)^2 + mass r (A ∩ C)^2 =
      mass r A^2 + mass r C^2 + 2 * mass r (A \ C) * mass r (C \ A) := by
  have diff := mass_diff r C A
  rw [inter_comm C A] at diff
  rw [eq_sub_of_add_eq (mass_union r A C), eq_sub_of_add_eq (mass_diff r A C),
    eq_sub_of_add_eq diff]
  ring

omit [Fintype V] in
theorem value_uncross (hr : 0 ≤ r) (A B C D : Finset V) :
    value G r ρ a A B + value G r ρ a C D +
        2*ρ * (mass r (A \ C) * mass r (C \ A) + mass r (B \ D) * mass r (D \ B)) ≤
      value G r ρ a (A ∩ C) (B ∪ D) + value G r ρ a (A ∪ C) (B ∩ D) := by
  unfold value
  linarith only [uncross hr G A B C D, congrArg (a * ·) (mass_union r A C),
    congrArg (a * ·) (mass_union r B D), congrArg (ρ * ·) (gain r A C), congrArg (ρ * ·) (gain r B D)]

def Near (r a : ℚ) (A B C D : Finset V) : Prop :=
  a ≤ mass r (A ∩ C) ∧ a ≤ mass r (B ∩ D)

omit [Fintype V] in
theorem Near.symm (h : Near r a A B C D) : Near r a C D A B := by
  unfold Near at *
  rwa [inter_comm C A, inter_comm D B]

theorem Data.close (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (nf : Nearly G r e f) (ng : Nearly G r e g)
    (near : Near r a (A.image f) (B.image f) (A.image g) (B.image g)) :
    mass r (A.image f \ A.image g) ≤ ρ ∧ mass r (B.image f \ B.image g) ≤ ρ := by
  let prod (S : Finset V) := mass r (S.image f \ S.image g) * mass r (S.image g \ S.image f)
  have low : 2*ρ * (prod A + prod B) ≤ 14*e := by
    have ub : a ≤ mass r (B.image f ∪ B.image g) :=
      (show a ≤ mass r (B.image f) by linarith only [h.moved nf P.right, h.rho]).trans
        (mass_mono h.pos.le subset_union_left)
    have ua : a ≤ mass r (A.image f ∪ A.image g) :=
      (show a ≤ mass r (A.image f) by linarith only [h.moved nf P.left, h.rho]).trans
        (mass_mono h.pos.le subset_union_left)
    unfold prod
    linarith only [value_uncross (G := G) (ρ := ρ) (a := a) h.pos.le
        (A.image f) (B.image f) (A.image g) (B.image g), h.image nf A B, h.image ng A B,
      P.best _ _ near.1 ub, P.best _ _ ua near.2]
  have d (S : Finset V) (hs : 2*ρ * prod S ≤ 14*e) :
      mass r (S.image f \ S.image g) ≤ ρ := by
    by_contra! big
    have rev := mass_diff r (S.image g) (S.image f)
    rw [inter_comm] at rev
    have gt : ρ/2 ≤ mass r (S.image g \ S.image f) := by
      linarith only [rev, big, h.small_e, h.rho, ng.loss S, mass_image h.pos.le f S,
        mass_diff r (S.image f) (S.image g)]
    have l := mul_le_mul big.le gt (by linarith only [h.rho]) (mass_nonneg h.pos.le _)
    unfold prod at hs
    linarith only [hs,mul_le_mul_of_nonneg_left l h.rho.le,h.cost,
      pow_pos h.rho 3]
  have pos (S : Finset V) : 0 ≤ 2*ρ * prod S :=
    mul_nonneg (by linarith only [h.rho]) (mul_nonneg (mass_nonneg h.pos.le _) (mass_nonneg h.pos.le _))
  exact ⟨d A (by linarith only [low,pos B]), d B (by linarith only [low,pos A])⟩

end CernyLinkExtrema
