module

public import Cerny.PairCover

/-!
# Triangles Sharing Two Vertices

Connect vertices x, y that rarely co-occur with a fixed pair a, b. Since the weights of
a, b, y sum to nearly at least 1, the probability that x appears without y is small;
measuring overlap with a fixed vertex bounds the variation across edges of this graph.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyLinkExtrema CernyOscillation
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G E : V → Finset V} {r δ γ a t t' : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}

def Partners (u : I → V → ℚ) (t : ℚ) (x y : V) : Prop :=
  ∃ b c, overlap u b c ≤ t ∧ overlap u b x ≤ t ∧ overlap u c x ≤ t ∧
    overlap u b y ≤ t ∧ overlap u c y ≤ t

noncomputable def partners (u : I → V → ℚ) (t : ℚ) (x : V) : Finset V :=
  univ.filter (Partners u t x)

omit [Nonempty I] [DecidableEq V] in
theorem mem_partners : y ∈ partners u t x ↔ Partners u t x y := by simp [partners]

omit [Nonempty I] [DecidableEq V] in
theorem partners_mono (u : I → V → ℚ) (le : t ≤ t') (x : V) : partners u t x ⊆ partners u t' x := by
  intro y h
  obtain ⟨b,c,bc,bx,cx,by',cy⟩ := mem_partners.mp h
  exact mem_partners.mpr ⟨b,c,bc.trans le,bx.trans le,cx.trans le,by'.trans le,cy.trans le⟩

omit [Nonempty I] [DecidableEq V] in
theorem partners_symm (u : I → V → ℚ) (t : ℚ) (x y : V) :
    y ∈ partners u t x ↔ x ∈ partners u t y := by
  simp only [mem_partners,Partners]
  constructor <;> rintro ⟨b,c,bc,bx,cx,by',cy⟩ <;> exact ⟨b,c,bc,by',cy,bx,cx⟩

omit [Nonempty I] [DecidableEq V] in
theorem Pattern.transport (h : Pattern M G r δ γ S u E) (w : List α) (x y : V) :
    overlap u (M.evalFrom x w) (M.evalFrom y w) ≤ overlap u x y + w.length*δ := by
  induction w generalizing x y with
  | nil => simp
  | cons z w ih =>
    rw [DFA.evalFrom_cons,DFA.evalFrom_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih (M.step x z) (M.step y z),(abs_le.mp (h.move z x y)).1]

omit [Nonempty I] in
theorem Pattern.send (h : Pattern M G r δ γ S u E) (w : List α)
    (room : t+w.length*δ ≤ t') (x : V) :
    (partners u t x).image (fun y => M.evalFrom y w) ⊆ partners u t' (M.evalFrom x w) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨b,c,bc,bx,cx,bz,cz⟩ := mem_partners.mp hz
  have pass (i j : V) (a : overlap u i j ≤ t) :=
    (h.transport w i j).trans ((add_le_add a le_rfl).trans room)
  exact mem_partners.mpr ⟨_,_,pass _ _ bc,pass _ _ bx,pass _ _ cx,pass _ _ bz,pass _ _ cz⟩

private theorem point {a b x y z : ℚ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    z*x + a*a + b*b + y*y ≤
      z*y + 1 + a*b + a*x + b*x + a*y + b*y := by
  have ax := sub_nonneg.mpr ha.2
  have bx := sub_nonneg.mpr hb.2
  have xx := sub_nonneg.mpr hx.2
  have yx := sub_nonneg.mpr hy.2
  have zx := sub_nonneg.mpr hz.2
  have A : z*x ≤ z*y + x*(1-y) := by
    linarith only [mul_nonneg (mul_nonneg hx.1 yx) zx,mul_nonneg (mul_nonneg hy.1 xx) hz.1]
  have B : x*(1-y) ≤ a*x+b*x+(1-a)*(1-b)*(1-y) := by
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg ax bx) yx) xx,
      mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hx.1) yx,
      mul_nonneg (mul_nonneg (add_nonneg ha.1 hb.1) hx.1) hy.1]
  linarith only [A,B,mul_nonneg ha.1 ax,mul_nonneg hb.1 bx,mul_nonneg hy.1 yx,
    mul_nonneg (mul_nonneg ha.1 hb.1) hy.1]

omit [DecidableEq V] in
theorem Pattern.weighted_step (h : Pattern M G r δ γ S u E) (low : ∀ x, a ≤ overlap u x x)
    (xy : y ∈ partners u t x) (F : I → ℚ) (unit : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    avg (fun i => F i * u i x) ≤ avg (fun i => F i * u i y) + (1-3*a+5*t) := by
  obtain ⟨b,c,bc,bx,cx,by',cy⟩ := mem_partners.mp xy
  have p := avg_mono fun i =>
    point (h.unit i b) (h.unit i c) (h.unit i x) (h.unit i y) (unit i)
  simp only [avg_add,avg_const] at p
  have lb := low b
  have lc := low c
  have ly := low y
  unfold overlap at *
  linarith only [p,lb,lc,ly,bc,bx,cx,by',cy]

omit [DecidableEq V] in
theorem Pattern.step (h : Pattern M G r δ γ S u E) (low : ∀ x, a ≤ overlap u x x)
    (xy : y ∈ partners u t x) (z : V) :
    overlap u z x ≤ overlap u z y + (1-3*a+5*t) :=
  h.weighted_step low xy (fun i => u i z) (fun i => h.unit i z)

end CernyPairCover
