module

public import Cerny.LinkLabels

/-!
# Required edges between two sets

We prove a Pollard-type inequality for symmetric graphs nearly preserved by
short words. Since one state can be sent to another while nearly preserving
a near-extremal pair of sets, for this pair the outgoing edge count from each
state to one side can be bounded by the average.
-/

@[expose] public section

namespace CernyLinkExtrema

open Finset CernyExpansion

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e ρ a : ℚ} {A B : Finset V} {K : ℕ}

private theorem product {u v μ : ℚ} (ha : 0 ≤ a) (hp : a ≤ p) (hμ : p ≤ μ)
    (hu : a ≤ u) (hv : a ≤ v) (mu : u ≤ μ) (mv : v ≤ μ) :
    μ * (a*(u+v+p-μ-a)) ≤ u*v*p := by
  rcases le_total (u+v) (μ+a) with h|h
  · linarith only [mul_nonneg (ha.trans hp) (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)),
      mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hμ) (sub_nonneg.mpr h))]
  · linarith only [mul_nonneg (ha.trans hp) (mul_nonneg (sub_nonneg.mpr mu) (sub_nonneg.mpr mv)),
      mul_nonneg (ha.trans (hp.trans hμ)) (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h))]

theorem Data.row_mean (h : Data G r p e ρ a) (P : Large G r ρ a A B)
    (pr : Preserves M G r e K) (hk : parts ρ ≤ K)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M) (x : V) :
    mass r B*p ≤ mass r (univ : Finset V)*(mass r (G x ∩ B) + 2*ρ) := by
  have all (y : V) : mass r (G y ∩ B) ≤ mass r (G x ∩ B) + 2*ρ := by
    obtain ⟨w,hw,ew,loss⟩ := h.return_word P pr hk one sync x y
    let U := piece M B w
    have move : mass r (G y ∩ U) ≤ mass r (G x ∩ B) + e := by
      rw [← ew]
      exact (pr w (by omega)).row x B
    have sub : G y ∩ B ⊆ (G y ∩ U) ∪ (B \ U) := by
      intro z hz
      obtain ⟨hy, hb⟩ := mem_inter.mp hz
      by_cases hu : z ∈ U
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, hu⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hu⟩)
    change mass r (B \ U) ≤ ρ at loss
    linarith only [move,loss,h.small_e,h.rho, mass_mono h.pos.le sub,
      mass_union r (G y ∩ U) (B \ U), mass_nonneg h.pos.le ((G y ∩ U) ∩ (B \ U))]
  have up := links_upper (G := G) h.pos.le univ B (fun y _ => all y)
  rw [links_flip h.sym] at up
  exact (links_lower (G := G) h.pos.le B univ (fun y _ => by simpa using h.degree y)).trans up

private theorem mean {u v μ l : ℚ} (hm : 0 < μ) (hu' : u ≤ 1)
    (hr : 0 < ρ) (cost : μ * (a*(u+v+p-μ-a)) ≤ u*v*p)
    (low : u * (v*p/μ - 2*ρ) ≤ l) : a*(u+v+p-μ-a) ≤ l + 2*ρ := by
  rw [mul_sub, ← mul_div_assoc, ← mul_assoc] at low
  have prod : a*(u+v+p-μ-a) ≤ u*v*p/μ :=
    (le_div_iff₀ hm).mpr (by linarith only [cost])
  linarith only [prod,low,mul_le_mul_of_nonneg_right hu' hr.le]

/-- a can be chosen up to the minimum of the two set masses and the minimum degree. -/
theorem pollard (h : Data G r p e ρ a) (pr : Preserves M G r e K) (hk : parts ρ ≤ K)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M)
    (hu : a ≤ mass r A) (hv : a ≤ mass r B) :
    a*(mass r A + mass r B + p - mass r (univ : Finset V) - a) ≤
      links r G A B + 16*ρ := by
  by_contra! fail
  obtain ⟨C,D,P,big⟩ := h.choose hu hv fail
  let μ := mass r (univ : Finset V)
  have cu : mass r C ≤ μ := mass_mono h.pos.le (subset_univ _)
  have du : mass r D ≤ μ := mass_mono h.pos.le (subset_univ _)
  have mp : 0 < μ := by linarith only [cu,h.ge,h.rho,P.left]
  have low : mass r C * (mass r D * p / μ - 2*ρ) ≤ links r G C D := by
    apply links_lower h.pos.le
    intro x _
    rw [sub_le_iff_le_add, div_le_iff₀ mp, mul_comm _ μ]
    exact h.row_mean P pr hk one sync x
  have key := mean mp (h.max C) h.rho
    (product h.ge h.le h.limit (by linarith only [h.rho,P.left]) (by linarith only [h.rho,P.right])
      cu du) low
  have sq (S : Finset V) : mass r S ^ 2 ≤ 1 := by
    nlinarith only [h.max S,mass_nonneg h.pos.le S]
  unfold μ at key
  unfold value at big
  linarith only [big,key,h.rho,mul_le_mul_of_nonneg_left (add_le_add (sq C) (sq D)) h.rho.le]

end CernyLinkExtrema
