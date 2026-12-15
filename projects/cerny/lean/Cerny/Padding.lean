module

public import Cerny.Ramp

/-!
# Charging Extra Cost Only to Added Vertices

Choose a set A containing Y and measure internal degrees. Edges into Y are counted only
from protected inputs, while remaining edges are charged to A \ Y.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H : ℚ} {J K : ℕ}
variable {A P Y : Finset V}
local notation "μ" => mass r (univ : Finset V)



variable {L : ℚ}

theorem Tests.split (h : Tests M G r p e J K)
    (sub : Y ⊆ A) (extra : mass r (A \ Y) ≤ L)
    (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (each : ∀ x ∈ A, mass r (G x ∩ Y) ≤ D+3/10^13)
    (hd : 0 ≤ D) {f : V → V} (nf : Nearly G r e f)
    {U : Finset V} (hit : U ⊆ Y.image f) :
    links r G U (A.image f) ≤ mass r U*D + L*D + 4/10^13 := by
  let B := A \ Y
  have eq : A.image f = B.image f ∪ Y.image f := by
    rw [← image_union,sdiff_union_of_subset sub]
  have self : links r G U (Y.image f) ≤ mass r U*(D+e) := by
    apply links_upper h.data.pos.le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hit hz)
    exact (nf.row x Y).trans (add_le_add (cap x hx) le_rfl)
  have other : links r G U (B.image f) ≤ mass r B * (D+3/10^13) + mass r B*e := by
    rw [links_flip h.data.sym]
    have mono : links r G (B.image f) U ≤ links r G (B.image f) (Y.image f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => mass_mono h.data.pos.le
        (inter_subset_inter (Subset.refl _) hit)) h.data.pos.le
    exact (mono.trans (links_image h.data.pos.le f B Y (fun x => nf.row x Y))).trans
      (add_le_add (links_upper h.data.pos.le _ _ (fun x hx => each x (mem_sdiff.mp hx).1)) le_rfl)
  have both : links r G U (A.image f) ≤ links r G U (B.image f) + links r G U (Y.image f) := by
    unfold links
    rw [eq,← mul_add,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ h.data.pos.le
    apply sum_le_sum
    intro x _
    rw [inter_union_distrib_left]
    linarith only [mass_union r (G x ∩ B.image f) (G x ∩ Y.image f),
      mass_nonneg h.data.pos.le ((G x ∩ B.image f) ∩ (G x ∩ Y.image f))]
  linarith only [both,other,self,h.data.max B,h.he,h.tiny,
    mul_le_mul_of_nonneg_right extra hd,
    mul_le_mul_of_nonneg_right (h.data.max B) h.data.error,
    mul_le_mul_of_nonneg_right (h.data.max U) h.data.error]

theorem Tests.almost_half (h : Tests M G r p e J K)
    (half : μ/2 ≤ mass r A+1/10^12) (large : 1/2 ≤ μ)
    (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 6*t ≤ μ) :
    score r t G A univ ≤ t*(μ/2-t) + 2/10^12 := by
  let B := univ.filter fun x => mass r (G x ∩ A) ≤ t
  have eq : score r t G A univ = mass r B*t - links r G B A := by
    exact exact_score (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => le_of_not_ge (fun l => hx (mem_filter.mpr ⟨mem_univ x,l⟩)))
  rw [eq]
  rcases le_total (mass r B) t with lt|ge
  · linarith only [mul_le_mul_of_nonneg_right lt ht,mul_le_mul_of_nonneg_right small ht,
      sq_nonneg t,links_nonneg h.data.pos.le G B A]
  have d : Data G r p e ((1/(J:ℚ))^2) t :=
    {h.data with ge := ht,le := by linarith only [tp,ht]}
  have q := pollard d h.keep h.long h.one h.sync ge
    (show t ≤ mass r A by linarith only [half,large,small])
  linarith only [q,mul_le_mul_of_nonneg_left half ht,mul_le_mul_of_nonneg_left tp ht,
    h.data.total,small,pow_le_pow_left₀ (by positivity) h.tiny 2]

theorem Tests.refined (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (limit : D ≤ 1/2) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (size : 1/10000 ≤ mass r P) (large : 1/2 ≤ μ)
    (non : 0 ≤ L) (space : μ/2 ≤ mass r Y + L)
    (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 6*t ≤ μ) :
    mass r P*t^2 + μ*t*(H-mass r P/2) ≤ μ*(H+L)*D + 3/10^12 := by
  obtain ⟨A,sub,half,extra,each⟩ := h.pad live hd limit cap size non space
  have unit : t ≤ 1 := by linarith only [small,h.data.total]
  have low (w : List α) (hw : w.length ≤ J) :
      H*t-(H+L)*D-5/10^13 ≤
      score r t G (A.image (fun x => M.evalFrom x w)) P := by
    let f := fun x => M.evalFrom x w
    let U := P ∩ Y.image f
    have m : H ≤ mass r U + 1/10^18 := live.2 w hw
    have bound := h.split sub extra cap each hd (h.short _ hw)
      (show U ⊆ Y.image f from inter_subset_right)
    have l := (CernyCutAverage.lower (G := G) h.data.pos.le U (A.image f) t).trans
      (mono h.data.pos.le inter_subset_left)
    rcases le_total D t with le|le
    · change _ ≤ score r t G (A.image f) P
      change links r G U (A.image f) ≤ _ at bound
      linarith only [l,bound,mul_le_mul_of_nonneg_right m (sub_nonneg.mpr le),unit,hd]
    have hn : 0 ≤ H := by linarith only [live.1,size]
    have ge : 0 ≤ score r t G (A.image f) P :=
      mul_nonneg h.data.pos.le (sum_nonneg fun _ _ => le_max_left _ _)
    change _ ≤ score r t G (A.image f) P
    linarith only [ge,mul_le_mul_of_nonneg_left le hn,mul_nonneg non hd]
  have sc := h.almost_half half large ht tp small
  have up := spread h.scale h.data h.hi h.he h.one h.short h.pos h.tiny A P ht unit low
  linarith only [up,mul_le_mul_of_nonneg_left sc (mass_nonneg h.data.pos.le P),
    h.data.max P,h.data.total]

end CernyCutAverage
