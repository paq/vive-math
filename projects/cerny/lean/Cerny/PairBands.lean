module

public import Cerny.PairArea

/-!
# Weight required across all levels of a common neighborhood

The weight avoiding two states is initially large on a fraction z of states.
We simultaneously apply the k-step expansion lower bound and the two-state
averaging upper bound.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyOscillation
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G E H : V → Finset V} {r δ γ a t R p z : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}


theorem Pattern.bands (h : Pattern M G r δ γ S u E) (f : Flow M R)
    (tiny : 0 ≤ δ) (small : δ ≤ 1/10^80) (ge : γ ≤ 1/10^12)
    (low : ∀ y, a ≤ overlap u y y) (cap : a ≤ 1/3) (big : 1/4 ≤ a)
    (start : p*10^12 ≤ mass R (G x \ E x)) (pd : z ≤ p)
    (b c : V) (bc : overlap u b c ≤ 1/10^11)
    (Z : Finset V) (many : z*10^12+1/10^64 ≤ mass R Z)
    (adj : ∀ w ∈ Z, overlap u b w ≤ 1/10^11 ∧ overlap u c w ≤ 1/10^11)
    (zd : 4/100000 ≤ z) (zu : z ≤ 2/5) (k : ℕ)
    (room : (k:ℚ)*(1-3*a+1/10^8) ≤ a-2/10^8) :
    (z-21/10^6)*((2*(k:ℚ)+1)*(a-2/10^8)-(k:ℚ)*(k+1:ℚ)*(1-3*a+1/10^8)) ≤
      a*(1-2*a)+1/10^10 := by
  let A := a-2/10^8
  let d := z-21/10^6
  let σ := 1-3*a+1/10^8
  have non : 0 ≤ σ := by unfold σ; linarith only [cap]
  have dp : 1/100000 ≤ d := by unfold d; linarith only [zd]
  have clique (w : V) (hw : w ∈ Z) : Z ⊆ partners u (1/10^11) w := by
    intro v hv
    exact mem_partners.mpr ⟨b,c,bc,(adj w hw).1,(adj w hw).2,(adj v hv).1,(adj v hv).2⟩
  have fit (j : ℕ) (le : j ≤ k) : d+(j:ℚ)*(2*d+2/10^5-2/10^5) ≤ 1-1/10^12 := by
    cases j with
    | zero => unfold d; norm_num; linarith only [zu]
    | succ j =>
      have step := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr le) non
      rw [Nat.cast_succ] at step ⊢
      unfold σ at step
      have exactp := h.ladder f tiny small ge low cap start
        (by linarith only [pd,zd]) Z many clique (by linarith only [zd]) zu j
        (by linarith only [step,room])
      unfold d
      linarith only [pd,exactp,Nat.cast_nonneg (α := ℚ) j]
  obtain ⟨t,lo,hi,pr⟩ := stable_partners h f tiny small x
  have all (w : V) (hw : w ∈ Z) : Z ⊆ partners u t w :=
    (clique w hw).trans (partners_mono u (by linarith only [lo]) w)
  have deg := f.double pr (partners_symm u t) Z all
    (by linarith only [many] : z*10^12 ≤ mass R Z) (by linarith only [zd]) zu
  have bound : Bounds (partners u t) R 1000000 ((2*d+2/10^5)*10^12) (1/10^50) :=
    ⟨f.pos,by norm_num,by norm_num [f.total],partners_symm u t,
      fun v => by unfold d; linarith only [deg v],by linarith only [dp],
      by norm_num,by norm_num,by norm_num⟩
  let F := shade u b c
  have step (q w : V) (ed : w ∈ partners u t q) : -F q ≤ -F w + σ := by
    have cmp := h.weighted_step low ((partners_symm u t q w).mp ed)
      (mask u b c) (h.unit_mask b c)
    unfold F shade σ
    linarith only [cmp,hi]
  have init : d*10^12 ≤ mass R (univ.filter fun y => -F y ≤ -A) := by
    refine (show d*10^12 ≤ mass R Z by unfold d; linarith only [many]).trans ?_
    apply mass_mono f.pos.le
    intro w hw
    obtain ⟨bw,cw⟩ := adj w hw
    exact mem_filter.mpr ⟨mem_univ _,by
      unfold F A
      linarith only [bw,cw,low w,(h.shade_bounds b c w).2]⟩
  apply le_trans _ (h.shade_limit f small low big b c bc)
  apply f.layer_sum F (fun v => (h.shade_bounds b c v).1) non k room
  intro i le
  have area := f.levels bound pr (fun v => -F v) non step init dp i
    (fun j hj => Or.inr (fit j (hj.trans le)))
  unfold A d at area
  linarith only [area]

/-- Take the number of levels to be the floor of a/σ; rounding does not weaken the lower bound. -/
theorem band_cost (big : 1/4 ≤ a) (cap : a ≤ 1/3)
    (zd : 4/100000 ≤ z) (zu : z ≤ 2/5)
    (all : ∀ k : ℕ, (k:ℚ)*(1-3*a+1/10^8) ≤ a-2/10^8 →
      (z-21/10^6)*((2*(k:ℚ)+1)*(a-2/10^8)-(k:ℚ)*(k+1:ℚ)*(1-3*a+1/10^8)) ≤
        a*(1-2*a)+1/10^10) :
    (z-21/10^6)*a ≤ (1-3*a)*(1-2*a) + 1/10^7 := by
  let A := a-2/10^8
  let σ := 1-3*a+1/10^8
  have pos : 0 < σ := by unfold σ; linarith only [cap]
  let k := ⌊A/σ⌋₊
  have le : (k:ℚ)*σ ≤ A :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (by unfold A; linarith only [big]) pos.le))
  have gt : A < (k+1:ℚ)*σ := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have up := mul_le_mul_of_nonneg_right (all k le) pos.le
  have rest := mul_nonneg (show 0 ≤ z-21/10^6 by linarith only [zd])
    (mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr gt.le))
  have cost : (z-21/10^6)*A^2 ≤ (a*(1-2*a)+1/10^10)*σ := by
    unfold A σ at *
    linarith only [up,rest]
  apply le_of_mul_le_mul_left _ (show 0 < a by linarith only [big])
  unfold A σ at cost
  linarith only [cost,cap,big,zd,mul_le_mul_of_nonneg_right zu
    (show 0 ≤ a by linarith only [big]),sq_nonneg a]

end CernyPairCover
