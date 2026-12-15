module

public import Cerny.LinkExtrema

/-!
# Classifying Words That Preserve Two-Set Extrema

Transferring a small subset from one side of two disjoint pairs changes cross-edges in proportion
to the quadratic increase, allowing equivalence classes to be distinguished by rectangle edge counts.
Thus the number of classes is bounded independently of the vertex count.
-/

@[expose] public section

namespace CernyLinkExtrema

open Finset CernyExpansion CernyLabels

universe uα

variable {α : Type uα} {V : Type*} [DecidableEq V] [Fintype V]
variable {G : V → Finset V} {r p e ρ a : ℚ} {A B C D : Finset V} {f g : V → V}

omit [Fintype V] [DecidableEq V] in
private theorem portion (hr : 0 < r) (hu : 2*r ≤ ρ) (big : ρ ≤ mass r A) :
    ∃ D ⊆ A, ρ/2 ≤ mass r D ∧ mass r D ≤ ρ := by
  let P (n : ℕ) := ρ/2 ≤ r*n
  have ex : ∃ n, P n := ⟨A.card, by unfold P; unfold mass at big; linarith⟩
  have le := Nat.find_min' ex (show P A.card by unfold P; unfold mass at big; linarith)
  obtain ⟨D, sub, hd⟩ := exists_subset_card_eq le
  refine ⟨D, sub, ?_, ?_⟩
  · rw [mass, hd]
    exact Nat.find_spec ex
  · rw [mass, hd]
    by_cases h : Nat.find ex = 0
    · rw [h, Nat.cast_zero, mul_zero]
      linarith
    have m := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    unfold P at m
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.find ex), Nat.cast_one] at m
    linarith

omit [Fintype V] in
private theorem links_union (G : V → Finset V) (r : ℚ) (B : Finset V) (hd : Disjoint A D) :
    links r G (A ∪ D) B = links r G A B + links r G D B := by
  unfold links
  rw [sum_union hd, mul_add]

private theorem transfer {x y z s t : ℚ} (he : 0 ≤ e) (hr : 0 < ρ)
    (hu : ρ ≤ 1) (hc : 100*e ≤ ρ^3) (hz : ρ/2 ≤ z) (hz' : z ≤ ρ) (h : x ≤ y+e)
    (cost : ρ*((x-z)^2+(y+z)^2) + s ≤ ρ*(x^2+y^2) + t + 14*e) :
    ρ^3/4 ≤ |s-t| := by
  have z0 : 0 ≤ z := by linarith
  have sq : ρ^2/4 ≤ z^2 := by nlinarith only [hz,z0,hr]
  have d : ρ*z*(x-y) ≤ e := by
    have rz : ρ*z ≤ 1 := by nlinarith only [hu,hz',z0]
    linarith only [mul_le_mul_of_nonneg_left (show x-y ≤ e by linarith) (mul_nonneg hr.le z0),
      mul_le_mul_of_nonneg_right rz he]
  linarith only [cost,hc,he,d,mul_le_mul_of_nonneg_left sq hr.le, neg_le_abs (s-t)]

theorem Data.separate (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (nf : Nearly G r e f) (ng : Nearly G r e g)
    (far : mass r (A.image f ∩ A.image g) < a) :
    ∃ D, ρ^3/4 ≤ |links r G D (B.image f) - links r G D (B.image g)| := by
  let U := A.image f
  let W := A.image g
  have hu : a + 5*ρ ≤ mass r U := h.moved nf P.left
  have hw : a + 5*ρ ≤ mass r W := h.moved ng P.left
  have big : ρ ≤ mass r (U \ W) := by
    change mass r (U ∩ W) < a at far
    linarith only [hu,far,h.rho,mass_diff r U W]
  obtain ⟨D,sub,h1,h2⟩ := portion h.pos h.unit big
  have du : D ⊆ U := sub.trans sdiff_subset
  have dw : Disjoint W D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub hy)).2 hx
  have u : mass r (U \ D) = mass r U - mass r D := by
    have eq := mass_diff r U D
    rw [inter_eq_right.mpr du] at eq
    linarith only [eq]
  have w : mass r (W ∪ D) = mass r W + mass r D := by
    have eq := mass_union r W D
    rwa [disjoint_iff_inter_eq_empty.mp dw, show mass r (∅ : Finset V) = 0 by simp [mass],
      add_zero] at eq
  have l : links r G (U \ D) (B.image f) =
      links r G U (B.image f) - links r G D (B.image f) := by
    have eq := links_union G r (B.image f) (show Disjoint (U \ D) D from sdiff_disjoint)
    rw [sdiff_union_of_subset du] at eq
    linarith only [eq]
  have bf := P.best (U \ D) (B.image f) (by linarith only [u,hu,h2,h.rho])
    (by linarith only [h.moved nf P.right,h.rho])
  have bg := P.best (W ∪ D) (B.image g)
    (by linarith only [w,hw,h1,h.rho]) (by linarith only [h.moved ng P.right,h.rho])
  refine ⟨D,transfer (x := mass r U) (y := mass r W) h.error h.rho h.small h.cost
    h1 h2 ?_ ?_⟩
  · exact (mass_image h.pos.le f A).trans (ng.loss A)
  · have hf : value G r ρ a A B ≤ value G r ρ a U (B.image f) + 7*e := h.image nf A B
    have hg : value G r ρ a A B ≤ value G r ρ a W (B.image g) + 7*e := h.image ng A B
    unfold value at bf bg hf hg
    rw [u,l] at bf
    rw [w,links_union G r _ dw] at bg
    linarith only [bf,bg,hf,hg]

def parts (ρ : ℚ) := CernyLinkPacking.bound (ρ^3/4)

variable {M : DFA α V} {K : ℕ}

def piece (M : DFA α V) (A : Finset V) (u : List α) :=
  A.image fun x => M.evalFrom x u

def Related (M : DFA α V) (r a : ℚ) (A B : Finset V) (u v : List α) :=
  Near r a (piece M A u) (piece M B u) (piece M A v) (piece M B v)

omit [Fintype V] in
private theorem bridge (hr : 0 ≤ r) (hrho : 0 < ρ) (big : a+5*ρ ≤ mass r A)
    (hab : mass r (A \ B) ≤ ρ) (hbc : mass r (B \ C) ≤ ρ) :
    a ≤ mass r (A ∩ C) := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)
  linarith only [mass_mono hr sub,hab,hbc,hrho,big,mass_diff r A C,
    mass_union r (A \ B) (B \ C),mass_nonneg hr ((A \ B) ∩ (B \ C))]

variable {u v w : List α}

theorem Data.trans (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (pr : Preserves M G r e K)
    (hu : u.length ≤ 2*K+1) (hv : v.length ≤ 2*K+1) (hw : w.length ≤ 2*K+1)
    (uv : Related M r a A B u v) (vw : Related M r a A B v w) : Related M r a A B u w := by
  have c := h.close P (pr u hu) (pr v hv) uv
  have d := h.close P (pr v hv) (pr w hw) vw
  exact ⟨bridge h.pos.le h.rho (h.moved (pr u hu) P.left) c.1 d.1,
    bridge h.pos.le h.rho (h.moved (pr u hu) P.right) c.2 d.2⟩

theorem Data.reflect (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (pr : Preserves M G r e K)
    (hu : u.length ≤ 2*K) (hv : v.length ≤ 2*K) (z : α)
    (uv : Related M r a A B (u ++ [z]) (v ++ [z])) : Related M r a A B u v := by
  have hu' : (u ++ [z]).length ≤ 2*K+1 := by simpa using Nat.succ_le_succ hu
  have hv' : (v ++ [z]).length ≤ 2*K+1 := by simpa using Nat.succ_le_succ hv
  have c := h.close P (pr _ hu') (pr _ hv') uv
  have bound (S : Finset V) (size : a+6*ρ ≤ mass r S)
      (near : mass r (piece M S (u ++ [z]) \ piece M S (v ++ [z])) ≤ ρ) :
      a ≤ mass r (piece M S u ∩ piece M S v) := by
    have hi := mass_image_inter h.pos.le _ (pr [z] (by simp)).loss (piece M S u) (piece M S v)
    have m : a+5*ρ ≤ mass r (piece M S (u ++ [z])) := h.moved (pr _ hu') size
    have eq (w : List α) :
        (piece M S w).image (fun x => M.evalFrom x [z]) = piece M S (w ++ [z]) := by
      simp only [piece, image_image, Function.comp_def, DFA.evalFrom_of_append]
    rw [eq,eq] at hi
    linarith only [m,near,hi,h.small_e,h.rho,
      mass_diff r (piece M S (u ++ [z])) (piece M S (v ++ [z]))]
  exact ⟨bound _ P.left c.1, bound _ P.right c.2⟩

theorem Data.labels (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (pr : Preserves M G r e K) (hk : parts ρ ≤ K) :
    ∃ (C : Type uα) (_ : Fintype C) (ℓ : List α → C), Fintype.card C ≤ K ∧
      AppendReflectsEq ℓ (2*K) ∧
      ∀ u v : List α, u.length ≤ 2*K+1 → v.length ≤ 2*K+1 →
        (ℓ u = ℓ v ↔ Related M r a A B u v) := by
  classical
  let W := {u : List α // u.length ≤ 2*K+1}
  have refl (u : W) : Related M r a A B u.val u.val := by
    simp only [Related,Near,inter_self,piece]
    constructor
    · linarith only [h.moved (pr u.val u.property) P.left,h.rho]
    · linarith only [h.moved (pr u.val u.property) P.right,h.rho]
  let R : Setoid W := {
    r := fun u v => Related M r a A B u.val v.val
    iseqv := {
      refl := refl
      symm := fun {_ _} huv => Near.symm huv
      trans := fun {u v w} => h.trans P pr u.property v.property w.property
    }
  }
  let L (c : Quotient R) := piece M A c.out.val
  let T (c : Quotient R) := piece M B c.out.val
  have eq (c d : Quotient R) (hcd : Near r a (L c) (T c) (L d) (T d)) : c = d := by
    have he : Quotient.mk R c.out = Quotient.mk R d.out := Quotient.sound hcd
    rwa [Quotient.out_eq, Quotient.out_eq] at he
  have inj : Function.Injective (fun c => (L c,T c)) := by
    intro c d hcd
    apply eq
    obtain ⟨le,te⟩ := Prod.mk.inj hcd
    rw [le,te]
    exact refl d.out
  let _ : Fintype (Quotient R) := Fintype.ofInjective _ inj
  have bound : Fintype.card (Quotient R) ≤ K := by
    apply le_trans _ hk
    have hρ := h.rho
    apply CernyLinkPacking.pairs (G := G) h.pos.le h.total (by positivity) L T
    intro c d ne
    have nf := pr c.out.val c.out.property
    have ng := pr d.out.val d.out.property
    by_cases ha : a ≤ mass r (L c ∩ L d)
    · have far : mass r (T c ∩ T d) < a := lt_of_not_ge fun hb => ne (eq _ _ ⟨ha,hb⟩)
      exact .inl (h.separate (P.flip h.sym) nf ng far)
    · exact .inr (h.separate P nf ng (lt_of_not_ge ha))
  let ℓ (u : List α) : Quotient R :=
    if hu : u.length ≤ 2*K+1 then Quotient.mk R ⟨u, hu⟩ else Quotient.mk R ⟨[], by simp⟩
  have iff (u v : List α) (hu : u.length ≤ 2*K+1) (hv : v.length ≤ 2*K+1) :
      ℓ u = ℓ v ↔ Related M r a A B u v := by
    unfold ℓ
    rw [dite_eq_left hu, dite_eq_left hv]
    exact Quotient.eq
  refine ⟨Quotient R, inferInstance, ℓ, bound, ?_, iff⟩
  intro u v hu hv z he
  apply (iff u v (by omega) (by omega)).mpr
  apply h.reflect P pr hu hv z
  exact (iff _ _ (by simpa using Nat.succ_le_succ hu)
    (by simpa using Nat.succ_le_succ hv)).mp he

theorem Data.return_word (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (pr : Preserves M G r e K) (hk : parts ρ ≤ K)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M) (x y : V) :
    ∃ w : List α, w.length ≤ 2*K ∧ M.evalFrom x w = y ∧ mass r (B \ piece M B w) ≤ ρ := by
  obtain ⟨C, inst, ℓ, bound, sep, iff⟩ := h.labels P pr hk
  have cover := initial_covers bound sep one sync (Set.singleton_nonempty x)
  have hy : y ∈ reached M {x} ℓ (2*K) (ℓ []) := by rw [cover]; trivial
  obtain ⟨w, hw, he, z, hz, hzy⟩ := hy
  rw [Set.mem_singleton_iff.mp hz] at hzy
  have close := (h.close P (pr [] (by simp)) (pr w (by omega))
    ((iff [] w (by simp) (by omega)).mp he.symm)).2
  exact ⟨w, hw, hzy, by simpa [piece] using close⟩

end CernyLinkExtrema
