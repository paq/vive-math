module

public import Cerny.PairMetric

/-!
# Expansion of the graph built from shared pairs

We slightly widen the overlap tolerance. Choosing an interval where the image
of a short word lies in the next graph while the degree barely increases allows
the expansion theorem of the original automaton to apply to this graph as well.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyOscillation

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {M : DFA α V} {G E : V → Finset V} {r δ γ a t t' R : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}

/-- To set K=10⁶ in the expansion theorem, we scale the total mass of the core to 10¹² here only. -/
structure Flow (M : DFA α V) (R : ℚ) : Prop where
  pos : 0 < R
  total : mass R (univ : Finset V) = 10^12
  one : ∀ x y, ∃ z, M.step x z = y
  sync : CernyReturn.Sync M
  keep : ∀ w : List α, w.length ≤ 2000001 → ∀ A : Finset V,
    mass R A ≤ mass R (A.image fun x => M.evalFrom x w) + 1/10^65

private theorem slow (F : ℚ → ℚ) (pos : ∀ s, 0 ≤ F s) (cap : ∀ s, F s ≤ 10^12) :
    ∃ t : ℚ, 1/10^10 ≤ t ∧ t ≤ 2/10^9 ∧ F (t+1/10^73) ≤ F (t-1/10^73) + 1/10^51 := by
  let w (i : ℕ) := 1/10^10+2*(i:ℚ)/10^73
  by_contra! fail
  have bound (i : ℕ) (hi : i ≤ 5*10^63) : (i:ℚ)/10^51 ≤ F (w i) := by
    induction i with
    | zero => simpa using pos (w 0)
    | succ i ih =>
      have old := ih (by omega)
      have idx : (i:ℚ) ≤ 5*10^63 := by exact_mod_cast (show i ≤ 5*10^63 by omega)
      have hn : 0 ≤ (i:ℚ) := by positivity
      have next := fail (w i+1/10^73) (by unfold w; linarith only [hn])
        (by unfold w; linarith only [idx])
      rw [add_sub_cancel_right] at next
      -- One step of w has width equal to two shifts.
      rw [show w (i+1) = w i+1/10^73+1/10^73 by unfold w; push_cast; ring]
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [next,old]
  have h := (bound _ le_rfl).trans (cap _)
  norm_num at h

variable (h : Pattern M G r δ γ S u E) (f : Flow M R)
include h f

private theorem transfer (small : δ ≤ 1/10^80)
    (room : t+1/10^79 ≤ t') (x y : V) :
    mass R (partners u t x) ≤ mass R (partners u t' y)+1/10^65 := by
  obtain ⟨z,rfl⟩ := f.one x y
  have m := h.send [z] (t := t) (t' := t') (by simp; linarith only [room,small]) x
  rw [DFA.evalFrom_singleton] at m
  exact (f.keep [z] (by simp) _).trans (add_le_add (mass_mono f.pos.le m) le_rfl)

theorem stable_partners (tiny : 0 ≤ δ) (small : δ ≤ 1/10^80)
    (anchor : V) :
    ∃ t, 1/10^10 ≤ t ∧ t ≤ 2/10^9 ∧
      Preserves M (partners u t) R (1/10^50) 1000000 := by
  obtain ⟨t,lo,hi,calm⟩ := slow (fun v => mass R (partners u v anchor))
    (fun _ => mass_nonneg f.pos.le _)
    (fun _ => (mass_mono f.pos.le (subset_univ _)).trans_eq f.total)
  let b := t+3/10^74
  refine ⟨t,lo,hi,?_⟩
  intro w len
  let F (y : V) := M.evalFrom y w
  refine ⟨fun A => (f.keep w len A).trans (add_le_add le_rfl (by norm_num)),?_⟩
  intro x A
  let H := partners u t x
  let B := partners u b (F x)
  have width : t + w.length*δ ≤ b := by
    have wl : (w.length:ℚ) ≤ 2000001 := by exact_mod_cast (show w.length ≤ 2000001 from len)
    unfold b
    linarith only [mul_le_mul_of_nonneg_right wl tiny,small]
  have gap : mass R B ≤ mass R H + 4/10^51 := by
    have left := transfer h f small (t := t-1/10^73) (t' := t) (by linarith) anchor x
    have right := transfer h f small (t := b) (t' := t+1/10^73) (by unfold b; linarith)
      (F x) anchor
    change mass R (partners u _ _) ≤ mass R (partners u _ _) + _ at calm
    unfold B H
    linarith only [left,right,calm]
  have pull : (H ∪ A).image F ⊆ B ∪ A.image F := by
    rw [image_union]
    exact union_subset_union (h.send w width x) (Subset.refl _)
  have room := (f.keep w len (H ∪ A)).trans (add_le_add (mass_mono f.pos.le pull) le_rfl)
  apply (mass_mono f.pos.le (inter_subset_inter
    (partners_mono u (show t ≤ b by unfold b; linarith) (F x)) (Subset.refl (A.image F)))).trans
  change mass R (B ∩ A.image F) ≤ mass R (H ∩ A) + _
  linarith only [mass_union R H A,mass_union R B (A.image F),room,gap,mass_image f.pos.le F A]

end CernyPairCover
