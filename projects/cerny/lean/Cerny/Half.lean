module

public import Cerny.CutAverage

/-!
# Inputs that every image must retain

Suppose that for every short word w, at least half of P remains in Yw.
Let A be the half of the states with the smallest degrees from Y.
First we move Y to upper-bound the number of edges between Y and A;
then we move A to lower-bound the same edge count.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H : ℚ} {J K : ℕ}
variable {A P Y : Finset V}
local notation "μ" => mass r (univ : Finset V)

structure Tests (M : DFA α V) (G : V → Finset V) (r p e : ℚ) (J K : ℕ) : Prop where
  data : Data G r p e ((1/(J:ℚ))^2) 0
  hi : ∀ x, mass r (G x) ≤ p+e
  he : e ≤ 2*(1/(J:ℚ))
  one : ∀ x y, ∃ z, M.step x z = y
  sync : Sync M
  keep : Preserves M G r e K
  long : parts ((1/(J:ℚ))^2) ≤ K
  width : J ≤ 2*K+1
  scale : Scale J
  pos : 0 < J
  tiny : 1/(J:ℚ) ≤ 1/10^18

def Protect (M : DFA α V) (r : ℚ) (J : ℕ) (P Y : Finset V) (H : ℚ) : Prop :=
  mass r P/2 ≤ H ∧ ∀ w : List α, w.length ≤ J →
    H ≤ mass r (P ∩ Y.image (fun x => M.evalFrom x w)) + 1/10^18

theorem Tests.short (h : Tests M G r p e J K) (w : List α) (hw : w.length ≤ J) :
    Nearly G r e (fun x => M.evalFrom x w) := h.keep w (hw.trans h.width)

theorem Tests.first (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (ht : 0 ≤ t) (ut : t ≤ 1) :
    μ*(mass r P/2*(t-D)) ≤ mass r P * score r t G Y univ + 3/10^16 := by
  have data := h.data
  have low (w) (hw : List.length w ≤ J) :
      mass r P/2*(t-D)-4/10^18 ≤
      score r t G (Y.image (fun x => M.evalFrom x w)) P := by
    let f := fun x => M.evalFrom x w
    let A := P ∩ Y.image f
    have m : mass r P/2 ≤ mass r A + 1/10^18 := live.1.trans (live.2 w hw)
    have u (x : V) (hx : x ∈ A) : mass r (G x ∩ Y.image f) ≤ D+e := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
      exact ((h.short w hw).row _ _).trans (add_le_add (cap _ hq) le_rfl)
    have l := (restricted (t := t) data.pos.le u).trans (mono data.pos.le inter_subset_left)
    rcases le_total D t with dt|dt
    · linarith only [l,data.max A,h.he,h.tiny,ut,hd,
        mul_le_mul_of_nonneg_right m (sub_nonneg.mpr dt),
        mul_le_mul_of_nonneg_right (data.max A) data.error]
    have ge : 0 ≤ score r t G (Y.image f) P :=
      mul_nonneg data.pos.le (sum_nonneg fun _ _ => le_max_left _ _)
    linarith only [ge,mul_nonpos_of_nonneg_of_nonpos (mass_nonneg data.pos.le P)
      (sub_nonpos.mpr dt)]
  have up := spread h.scale data h.hi h.he h.one h.short h.pos h.tiny Y P ht ut low
  linarith only [up,data.total]

theorem Tests.half (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (size : 1/10000 ≤ mass r P) :
    ∃ A : Finset V, μ/2 ≤ mass r A ∧
      links r G Y A ≤ μ/2*D + 1/10^11 := by
  have data := h.data
  obtain ⟨A,t,ht,ut,low,up,eq⟩ := median data ⟨M.start⟩ Y
  have l := h.first live hd cap ht ut
  rw [eq] at l
  refine ⟨A,low,?_⟩
  rw [links_flip data.sym Y A]
  have unit := data.unit
  have tiny := pow_le_pow_left₀ (by positivity) h.tiny 2
  have small : mass r A*t ≤ μ/2*t+1/10^18 := by
    linarith only [unit,tiny,mul_le_mul_of_nonneg_right up ht,
      mul_le_mul_of_nonneg_left ut data.pos.le]
  apply le_of_mul_le_mul_left _ (by linarith only [size] : 0 < mass r P)
  linarith only [l,mul_le_mul_of_nonneg_left small (mass_nonneg data.pos.le P),size]

theorem Tests.score_le (h : Tests M G r p e J K)
    (half : μ/2 ≤ mass r A) (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 4*t ≤ μ) :
    score r t G A univ ≤ t*(μ/2-t) + 1/10^16 := by
  let B := univ.filter fun x => mass r (G x ∩ A) ≤ t
  have eq : score r t G A univ = mass r B*t - links r G B A := by
    exact exact_score (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => le_of_not_ge (fun l => hx (mem_filter.mpr ⟨mem_univ x,l⟩)))
  rw [eq]
  rcases le_total (mass r B) t with lt|ge
  · linarith only [mul_le_mul_of_nonneg_right lt ht,mul_le_mul_of_nonneg_right small ht,
      links_nonneg h.data.pos.le G B A]
  have d : Data G r p e ((1/(J:ℚ))^2) t :=
    {h.data with ge := ht, le := by linarith}
  have q := pollard d h.keep h.long h.one h.sync ge
    (show t ≤ mass r A by linarith)
  linarith only [q,mul_le_mul_of_nonneg_left half ht,mul_le_mul_of_nonneg_left tp ht,
    pow_le_pow_left₀ (by positivity) h.tiny 2]

theorem Tests.second (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 4*t ≤ μ)
    (half : μ/2 ≤ mass r A) :
    mass r P*t^2 + μ*t*(H-mass r P/2) ≤ μ*links r G Y A + 1/10^15 := by
  have data := h.data
  have unit : t ≤ 1 := by linarith only [small,data.total]
  have low (w : List α) (hw : w.length ≤ J) :
      H*t-links r G Y A-4/10^18 ≤
      score r t G (A.image (fun x => M.evalFrom x w)) P := by
    let f := fun x => M.evalFrom x w
    let U := P ∩ Y.image f
    have m : H ≤ mass r U + 1/10^18 := live.2 w hw
    have le : links r G U (A.image f) ≤ links r G (Y.image f) (A.image f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => mass_nonneg data.pos.le _)) data.pos.le
    have up := le.trans (links_image data.pos.le f Y A (fun _ => (h.short w hw).row _ _))
    have l := (CernyCutAverage.lower (G := G) data.pos.le U (A.image f) t).trans
      (mono data.pos.le inter_subset_left)
    linarith only [l,mul_le_mul_of_nonneg_right m ht,unit,up,h.he,h.tiny,
      mul_le_mul_of_nonneg_right (data.max Y) data.error]
  have sc := h.score_le half ht tp small
  have up := spread h.scale data h.hi h.he h.one h.short h.pos h.tiny A P ht unit low
  linarith only [up,mul_le_mul_of_nonneg_left sc (mass_nonneg data.pos.le P),data.max P,data.total]

/-- If P is large and every short image contains at least half of P, then the internal degree of the image has a positive lower bound. -/
theorem Tests.force (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (size : 1/10000 ≤ mass r P)
    (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 4*t ≤ μ) :
    mass r P*t^2 + μ*t*(H-mass r P/2) ≤ μ^2/2*D + 2/10^11 := by
  obtain ⟨A,half,ub⟩ := h.half live hd cap size
  linarith only [h.second live ht tp small half,
    mul_le_mul_of_nonneg_left ub (mass_nonneg h.data.pos.le (univ : Finset V)),h.data.total]

/-- When bounding the cut sum from one side only, the size of the image itself can also be used. -/
theorem Tests.direct (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (size : 1/10000 ≤ mass r P)
    (ht : 0 ≤ t) (tp : t ≤ p) (small : 2*t ≤ μ) (le : t ≤ mass r Y) :
    t*(mass r Y+p-μ/2-t) ≤ μ/2*D + 2/10^11 := by
  obtain ⟨A,half,ub⟩ := h.half live hd cap size
  have d : Data G r p e ((1/(J:ℚ))^2) t := {h.data with ge := ht,le := tp}
  have q := pollard d h.keep h.long h.one h.sync le (show t ≤ mass r A by linarith)
  linarith only [q,ub,mul_le_mul_of_nonneg_left half ht,pow_le_pow_left₀ (by positivity) h.tiny 2]

end CernyCutAverage
