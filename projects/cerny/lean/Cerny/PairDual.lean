module

public import Cerny.PairSpread

/-!
# Doubling Minimum Degree via Complement Expansion

When image loss is small, rows of the complement graph are nearly preserved.
If Z is a clique, the complement has no edges inside Z, pushing the minimum degree
of the original graph nearly up to 2|Z|.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion

variable {α V : Type*} [Fintype V] [DecidableEq V]
variable {M : DFA α V} {H : V → Finset V} {R z : ℚ}

theorem Flow.compare (f : Flow M R) (pr : Preserves M H R (1/10^50) 1000000)
    (x y : V) : mass R (H y) ≤ mass R (H x)+2/10^50 := by
  obtain ⟨l,rfl⟩ := f.one x y
  let F (q : V) := M.evalFrom q [l]
  have large := f.keep [l] (by simp) univ
  have row := (pr [l] (by simp)).row x univ
  rw [inter_univ] at row
  have size := mass_mono f.pos.le (subset_univ (H (F x) ∪ univ.image F))
  change mass R (H (F x)) ≤ _
  linarith only [size,row,large,mass_union R (H (F x)) (univ.image F)]

private theorem full (R : ℚ) (U B : Finset V) :
    mass R (U ∩ B)+mass R (Uᶜ ∩ B) = mass R B := by
  rw [inter_comm,inter_comm Uᶜ,← sdiff_eq_inter_compl,add_comm]
  exact mass_diff R B U

theorem Flow.dual (f : Flow M R) (pr : Preserves M H R (1/10^50) 1000000) :
    Preserves M (fun x => (H x)ᶜ) R (5/10^50) 1000000 := by
  intro w len
  let F (q : V) := M.evalFrom q w
  have loss := f.keep w len
  refine ⟨fun A => (loss A).trans (add_le_add le_rfl (by norm_num)),?_⟩
  intro x B
  have row := (pr w len).row x Bᶜ
  have sub : H (F x) ∪ univ.image F ⊆ univ := subset_univ _
  have size := mass_mono f.pos.le sub
  have split : H (F x) ∩ univ.image F ⊆
      (H (F x) ∩ B.image F) ∪ (H (F x) ∩ Bᶜ.image F) := by
    intro v hv
    obtain ⟨edge,hit⟩ := mem_inter.mp hv
    obtain ⟨q,_,rfl⟩ := mem_image.mp hit
    by_cases hq : q ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨edge,mem_image_of_mem _ hq⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨edge,mem_image_of_mem _ (mem_compl.mpr hq)⟩)
  have use := mass_mono f.pos.le split
  have eq := full R B (H x)
  rw [inter_comm B,inter_comm Bᶜ] at eq
  change mass R ((H (F x))ᶜ ∩ B.image F) ≤ _
  linarith only [f.compare pr (F x) x,loss univ,size,row,use,eq,full R (H x) B,full R (H (F x)) (B.image F),
    mass_image f.pos.le F B,mass_union R (H (F x)) (univ.image F),
    mass_union R (H (F x) ∩ B.image F) (H (F x) ∩ Bᶜ.image F),
    mass_nonneg f.pos.le ((H (F x) ∩ B.image F) ∩ (H (F x) ∩ Bᶜ.image F))]

theorem Flow.double (f : Flow M R) (pr : Preserves M H R (1/10^50) 1000000)
    (symm : ∀ x y, y ∈ H x ↔ x ∈ H y) (Z : Finset V)
    (clique : ∀ x ∈ Z, Z ⊆ H x) (size : z*10^12 ≤ mass R Z)
    (low : 1/100000 ≤ z) (up : z ≤ 2/5) (x : V) :
    (2*z-21/10^6)*10^12 ≤ mass R (H x) := by
  by_contra! small
  let d := (1-2*z+20/10^6)*10^12 + 1
  have deg (y : V) : d ≤ mass R (H y)ᶜ := by
    have h := full R (H y) univ
    rw [inter_univ,inter_univ,f.total] at h
    unfold d
    linarith only [h,small,f.compare pr x y]
  have b : Bounds (fun y => (H y)ᶜ) R 1000000 d (5/10^50) :=
    ⟨f.pos,by norm_num,by norm_num [f.total],fun y w => by simp [symm y w],
      deg,by unfold d; linarith only [up],by norm_num,by norm_num,by norm_num⟩
  have empty : links R (fun y => (H y)ᶜ) Z Z = 0 := by
    have none (y : V) (hy : y ∈ Z) : (H y)ᶜ ∩ Z = ∅ := by
      exact eq_empty_of_forall_notMem fun w h =>
        mem_compl.mp (mem_inter.mp h).1 (clique y hy (mem_inter.mp h).2)
    unfold links
    rw [sum_eq_zero fun y hy => by rw [none y hy]; simp [mass],mul_zero]
  have big : 1 ≤ mass R Z := by linarith only [low,size]
  have upper := expansion b (f.dual pr) f.one f.sync big big empty
  unfold d at upper
  norm_num at upper
  linarith only [size,upper]

end CernyPairCover
