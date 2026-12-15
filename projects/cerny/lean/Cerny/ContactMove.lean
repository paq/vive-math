module

public import Cerny.Contact

/-!
# Two Sets Nearly Preserving the Extremum

When intersections and unions are admissible, the symmetric difference appears in a quadratic term.
When the two sets are disjoint, shifting a small part of one into the other creates
an intersection discrepancy on some members of the family.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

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
private theorem uncross (hr : 0 ≤ r) (A C D : Finset V) :
    miss r A D + miss r C D ≤ miss r (A ∩ C) D + miss r (A ∪ C) D := by
  have v := mass_union r (A ∩ D) (C ∩ D)
  rw [← union_inter_distrib_right,show A ∩ D ∩ (C ∩ D) = A ∩ C ∩ D by ext; simp] at v
  have left := mass_mono hr (inter_subset_inter
    (inter_subset_left (s₁ := A) (s₂ := C)) (Subset.refl D))
  have right := mass_mono hr (inter_subset_inter
    (inter_subset_right (s₁ := A) (s₂ := C)) (Subset.refl D))
  unfold miss
  have l₀ := le_max_left 0 (t-mass r (A ∩ C ∩ D))
  have l₁ := le_max_right 0 (t-mass r (A ∩ C ∩ D))
  have r₀ := le_max_left 0 (t-mass r ((A ∪ C) ∩ D))
  have r₁ := le_max_right 0 (t-mass r ((A ∪ C) ∩ D))
  rw [max_def 0 (t-mass r (A ∩ D)),max_def 0 (t-mass r (C ∩ D))]
  split_ifs <;> linarith

omit [Nonempty I] in
theorem Sample.bounds (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : w.length ≤ K) :
    t+10*gap ≤ mass r (piece M A w) ∧ mass r (piece M A w) + 10*gap ≤ μ-a+t := by
  have l := h.keep w hw A
  unfold tiny at l
  constructor
  · unfold t gap
    linarith only [l,ex.bot]
  exact (add_le_add_left (mass_image h.pos.le _ _) _).trans ex.ceiling

omit [Nonempty I] in
theorem Sample.close (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : w.length ≤ K) (hv : v.length ≤ K)
    (near : mass r (piece M A w \ piece M A v) ≤ 5*gap) :
    mass r (piece M A w \ piece M A v) ≤ gap := by
  let B := piece M A w
  let C := piece M A v
  have ord : mass r B ≤ mass r C + tiny :=
    (mass_image h.pos.le _ _).trans (h.keep v hv A)
  obtain ⟨l,u⟩ := h.bounds ex hw
  obtain ⟨l',u'⟩ := h.bounds ex hv
  have di := mass_diff r B C
  have un := mass_union r B C
  change t+10*gap ≤ mass r B at l
  change mass r C + 10*gap ≤ μ-a+t at u'
  change mass r (B \ C) ≤ 5*gap at near
  have gp : 0 < gap := by norm_num [gap]
  have i := ex.best (B ∩ C) ⟨by linarith only [di,l,near,gp],by
    linarith only [mass_mono h.pos.le (inter_subset_right (s₁ := B) (s₂ := C)),u',gp]⟩
  have j := ex.best (B ∪ C) ⟨by
    linarith only [l,gp,mass_mono h.pos.le (subset_union_left (s₁ := B) (s₂ := C))],
    by linarith only [un,di,u',near,gp]⟩
  have cmp : deficit r F B + deficit r F C ≤ deficit r F (B ∩ C) + deficit r F (B ∪ C) := by
    unfold deficit
    rw [← avg_add,← avg_add]
    exact avg_mono fun k => uncross h.pos.le B C (F k)
  have pb : merit r F A ≤ merit r F B + 4*tiny := h.image hw A
  have pc : merit r F A ≤ merit r F C + 4*tiny := h.image hv A
  have d : 2*gap*mass r (B \ C)*mass r (C \ B) ≤ 8*tiny := by
    unfold merit at *
    linarith only [i,j,pb,pc,congrArg (gap * ·) (gain r B C),congrArg (t * ·) un,
      mul_le_mul_of_nonneg_left cmp (mass_nonneg h.pos.le (univ : Finset V))]
  change mass r (B \ C) ≤ gap
  by_contra! fail
  have back := mass_diff r C B
  rw [inter_comm C B] at back
  unfold gap tiny at *
  have z : 1/10^14/2 ≤ mass r (C \ B) := by linarith only [back,ord,di,fail]
  linarith only [d,mul_le_mul fail.le z (by norm_num) (mass_nonneg h.pos.le _)]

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
private theorem exchange (hr : 0 ≤ r) (sub : D ⊆ B) (dis : Disjoint C D) (U : Finset V) :
    miss r B U + miss r C U ≤ miss r (B \ D) U + miss r (C ∪ D) U +
      max 0 (mass r (B ∩ U) - mass r (C ∩ U)) := by
  have eq : mass r (B \ D ∩ U) + mass r ((C ∪ D) ∩ U) =
      mass r (B ∩ U) + mass r (C ∩ U) := by
    have one : Disjoint (B \ D ∩ U) (D ∩ U) := sdiff_disjoint.mono inter_subset_left inter_subset_left
    have two : Disjoint (C ∩ U) (D ∩ U) := dis.mono inter_subset_left inter_subset_left
    have qb := mass_union r (B \ D ∩ U) (D ∩ U)
    have qc := mass_union r (C ∩ U) (D ∩ U)
    rw [← union_inter_distrib_right,sdiff_union_of_subset sub,disjoint_iff_inter_eq_empty.mp one] at qb
    rw [← union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp two] at qc
    linarith only [qb,qc]
  have l := mass_mono hr (inter_subset_inter
    (sdiff_subset (s := B) (t := D)) (Subset.refl U))
  unfold miss
  have cmp := sub_le_iff_le_add.mp (le_max_right 0 (mass r (B ∩ U) - mass r (C ∩ U)))
  have non := le_max_left 0 (mass r (B ∩ U) - mass r (C ∩ U))
  have l₀ := le_max_left 0 (t-mass r (B \ D ∩ U))
  have l₁ := le_max_right 0 (t-mass r (B \ D ∩ U))
  have r₀ := le_max_left 0 (t-mass r ((C ∪ D) ∩ U))
  have r₁ := le_max_right 0 (t-mass r ((C ∪ D) ∩ U))
  rw [max_def 0 (t-mass r (B ∩ U)),max_def 0 (t-mass r (C ∩ U))]
  split_ifs <;> linarith

def sep : ℚ := 1/10^44

omit [Nonempty I] in
theorem Sample.separate (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : w.length ≤ K) (hv : v.length ≤ K)
    (far : gap ≤ mass r (piece M A w \ piece M A v)) :
    sep ≤ μ * avg (fun i => Max.max 0 (mass r (piece M A w ∩ F i)-mass r (piece M A v ∩ F i))) := by
  let B := piece M A w
  let C := piece M A v
  have rev : mass r B ≤ mass r C + tiny :=
    (mass_image h.pos.le _ _).trans (h.keep v hv A)
  obtain ⟨D,sub,lo,hi⟩ := portion h.pos h.unit far
  have sb : D ⊆ B := sub.trans sdiff_subset
  have dis : Disjoint C D := disjoint_left.mpr fun _ hk hu => (mem_sdiff.mp (sub hu)).2 hk
  have eq : mass r (B \ D) = mass r B-mass r D := by
    have val := mass_diff r B D
    rw [inter_eq_right.mpr sb] at val
    linarith only [val]
  have eq' : mass r (C ∪ D) = mass r C+mass r D := by
    have val := mass_union r C D
    rw [disjoint_iff_inter_eq_empty.mp dis,show mass r (∅ : Finset V) = 0 by simp [mass]] at val
    linarith only [val]
  have gp : 0 < gap := by norm_num [gap]
  have l : t+10*gap ≤ mass r B := (h.bounds ex hw).1
  have u : mass r B + 10*gap ≤ μ-a+t := (h.bounds ex hw).2
  have l' : t+10*gap ≤ mass r C := (h.bounds ex hv).1
  have u' : mass r C + 10*gap ≤ μ-a+t := (h.bounds ex hv).2
  have small := ex.best (B \ D) ⟨by linarith only [l,eq,hi,gp],by linarith only [u,eq,lo,gp]⟩
  have large := ex.best (C ∪ D) ⟨by linarith only [l',eq',lo,gp],by linarith only [u',eq',hi,gp]⟩
  have cmp := avg_mono fun i => exchange h.pos.le sb dis (F i)
  simp only [avg_add] at cmp
  have pb : merit r F A ≤ merit r F B + 4*tiny := h.image hw A
  have pc : merit r F A ≤ merit r F C + 4*tiny := h.image hv A
  unfold merit deficit at small large pb pc
  rw [eq] at small
  rw [eq'] at large
  have q : gap*(mass r D)^2 ≤
      μ * avg (fun i => Max.max 0 (mass r (B ∩ F i) - mass r (C ∩ F i))) + 8*tiny := by
    have ord : 0 ≤ mass r D+2*(mass r C-mass r B) := by
      unfold gap tiny at *
      linarith only [rev,lo]
    linarith only [small,large,pb,pc,mul_le_mul_of_nonneg_left cmp
      (mass_nonneg h.pos.le (univ : Finset V)),mul_nonneg (mul_nonneg gp.le (mass_nonneg h.pos.le D)) ord]
  change sep ≤ μ * avg (fun i => Max.max 0 (mass r (B ∩ F i)-mass r (C ∩ F i)))
  unfold sep gap tiny at *
  linarith only [q,pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/10^14/2) lo 2]

end CernyContact
