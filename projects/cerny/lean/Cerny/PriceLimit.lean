module

public import Cerny.Common

/-!
# Price profile after taking automaton size to infinity first

We observe all levels along a single subsequence. If a positive cubic coefficient survives,
the improvement available at each level is bounded by a summable sequence.
-/

@[expose] public section

namespace CernyPriceLimit

open Finset Filter CernyScale CernyPriceIteration CernyCommon CernyRanks CernyReturn
open CernyFixedDepth CernySparseCore
open scoped Topology Classical

universe u v

structure Sample where
  α : Type u
  Q : Type v
  inst : Fintype Q
  eqQ : DecidableEq Q
  M : DFA α Q
  sync : Sync M

attribute [local instance] Sample.inst Sample.eqQ

variable (s : Sample.{u,v})

def Sample.size := Fintype.card s.Q

theorem Sample.pos : 0 < s.size := Fintype.card_pos_iff.mpr ⟨s.M.start⟩

noncomputable def Sample.profile (i : ℕ) := (value s.M (2^i) : ℝ)/(s.size:ℝ)^3

theorem Sample.range (i : ℕ) : s.profile i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < s.size := by exact_mod_cast s.pos
  refine ⟨by unfold profile; positivity, (div_le_iff₀ (by positivity : 0 < (s.size:ℝ)^3)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast cap s.M (2^i)

theorem Sample.mono : Monotone s.profile := by
  intro i j le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast value_mono s.M (Nat.pow_le_pow_right (by decide : 0 < 2) le)

theorem Sample.low {j : ℕ} (hj : 0 < j) (late : Slow s.M j) :
    1/(j:ℝ) ≤ s.profile 0 := by
  obtain ⟨w,h,eq⟩ := start s.sync (q := 1) (by decide)
  have large : s.size^3 < j*w.length := lt_of_not_ge fun l => late ⟨w,l,h⟩
  have up : (s.size:ℝ)^3 ≤ (value s.M 1:ℝ)*j := by
    have ll : s.size^3 ≤ value s.M 1 * j := by
      rw [← eq,mul_comm _ j]
      exact large.le.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast ll
  have hn : (0:ℝ) < s.size := by exact_mod_cast s.pos
  rw [profile,pow_zero,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact up

theorem Sample.signal {i : ℕ} {d A : ℝ} (h : Signal s.M (2^i) d A) :
    s.profile i + d ≤ s.profile (i+1) + A/s.size := by
  have hn : (0:ℝ) < s.size := by exact_mod_cast s.pos
  have b : value s.M (2^i) + d*(s.size:ℝ)^3 ≤
      value s.M (2*(2^i)) + A*(s.size:ℝ)^2 := h.bound
  unfold profile
  rw [← pow_succ'] at b
  field_simp
  linarith only [b]

variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

structure Limit (a : ℕ → Sample.{u,v}) (f : ℕ → ℝ) : Prop where
  mem : ∀ k, F (a k).α (a k).Q (a k).M
  size : Tendsto (fun k => (a k).size) atTop atTop
  lim : ∀ i, Tendsto (fun k => (a k).profile i) atTop (𝓝 (f i))

variable {F} {a : ℕ → Sample.{u,v}} {f : ℕ → ℝ}

/-- Strong connectivity is not needed; both the alphabet and the state set may vary across automata. -/
theorem extract (bad : ¬ Subcubic F) :
    ∃ (a : ℕ → Sample.{u,v}) (f : ℕ → ℝ), Limit F a f ∧ 0 < f 0 := by
  obtain ⟨j,hj,h⟩ := slow_of_failure bad
  have ex (k : ℕ) : ∃ t : Sample.{u,v},
      F t.α t.Q t.M ∧ k ≤ t.size ∧ 1/(j:ℝ) ≤ t.profile 0 := by
    obtain ⟨α,Q,inst,M,mem,hs,large,late⟩ := h k
    let t : Sample.{u,v} := ⟨α,Q,inst,Classical.decEq Q,M,hs⟩
    exact ⟨t,mem,large,t.low hj late⟩
  choose b mem big low using ex
  have comp : IsCompact {g : ℕ → ℝ | ∀ i, g i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨f,_,φ,mono,lim⟩ :=
    comp.tendsto_subseq (x := fun k => (b k).profile) (fun k => (b k).range)
  have to_inf : Tendsto (fun k => (b k).size) atTop atTop :=
    tendsto_atTop_mono big tendsto_id
  have conv (i : ℕ) : Tendsto (fun k => (b (φ k)).profile i) atTop (𝓝 (f i)) :=
    tendsto_pi_nhds.mp lim i
  refine ⟨b ∘ φ,f,⟨fun k => mem _,to_inf.comp mono.tendsto_atTop,conv⟩,?_⟩
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1/j)
    (ge_of_tendsto (conv 0) (Eventually.of_forall fun k => low _))

theorem Limit.unit (h : Limit F a f) (i : ℕ) : f i ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (h.lim i) (Eventually.of_forall fun k => (a k).range i)

theorem Limit.mono (h : Limit F a f) : Monotone f := fun i j le =>
  le_of_tendsto_of_tendsto' (h.lim i) (h.lim j) (fun k => (a k).mono le)

def gap (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

theorem Limit.summable (h : Limit F a f) : Summable (gap f) := by
  apply summable_of_sum_range_le (c := 1-f 0) (fun i =>
    sub_nonneg.mpr (h.mono (Nat.le_succ i)))
  intro k
  rw [sum_range_sub]
  exact sub_le_sub (h.unit k).2 le_rfl

theorem Limit.fixed (h : Limit F a f) : improve (gap f) f = f := by
  funext i
  rw [improve,gap,sub_sub_cancel,max_eq_right (h.unit i).1,min_self]

/-- Existence of a limit with a positive initial value is equivalent to failure of a uniform subcubic bound. -/
theorem characterization :
    (¬ Subcubic F) ↔ ∃ (a : ℕ → Sample.{u,v}) (f : ℕ → ℝ),
      Limit F a f ∧ 0 < f 0 ∧ improve (gap f) f = f := by
  constructor
  · intro bad
    obtain ⟨b,g,h,pos⟩ := extract bad
    exact ⟨b,g,h,pos,h.fixed⟩
  rintro ⟨b,g,h,pos,_⟩ sub
  obtain ⟨N,short⟩ := sub (g 0/2) (by positivity)
  have tail : Tendsto (fun k => ((b k).size:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp h.size).inv_tendsto_atTop
  have bound : g 0 ≤ g 0/2 + 0 := by
    apply le_of_tendsto_of_tendsto (h.lim 0) (tendsto_const_nhds.add tail)
    filter_upwards [h.size.eventually (eventually_ge_atTop N)] with k hk
    let s := b k
    obtain ⟨w,len,p,one⟩ := short s.M (h.mem k) s.sync hk
    have card : (states s.M w).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro u v hu hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact (one x).trans (one y).symm
    have fee : (value s.M 1:ℝ) ≤ w.length + (s.size:ℝ)^2 := by
      have c : value s.M 1 ≤ w.length + s.size^2 := by
        apply (lower s.M 1 w).trans
        rw [cost,one_mul]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ card).trans (by simp [Sample.size])) _
      exact_mod_cast c
    have hn : (0:ℝ) < s.size := by exact_mod_cast s.pos
    change (value s.M (2^0):ℝ)/(s.size:ℝ)^3 ≤ g 0/2 + (s.size:ℝ)⁻¹
    change (w.length:ℝ) ≤ g 0/2 * (s.size:ℝ)^3 at len
    rw [pow_zero]
    field_simp
    linarith only [len,fee]
  linarith

theorem Limit.no_signal (h : Limit F a f) {i : ℕ} {d : ℝ}
    (lt : gap f i < d) (A : ℝ) :
    ∀ᶠ k in atTop, ¬ Signal (a k).M (2^i) d A := by
  have tail : Tendsto (fun k => A/((a k).size:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := A)).mul
      (tendsto_natCast_atTop_atTop.comp h.size).inv_tendsto_atTop
  have edge : f (i+1) + 0 < f i + d := by unfold gap at lt; linarith
  filter_upwards [Tendsto.eventually_lt
    ((h.lim (i+1)).add tail) ((h.lim i).add tendsto_const_nhds) edge] with k hk
  exact fun hit => hk.not_ge ((a k).signal hit)

/-- Arbitrarily far out, there is an increment smaller than any prescribed multiple of the harmonic series. -/
theorem Limit.valley (h : Limit F a f) {c : ℝ} (pos : 0 < c) (L : ℕ) :
    ∃ i, L ≤ i ∧ gap f i < c/((i:ℝ)+1) := by
  by_contra! bad
  let y (j : ℕ) := (1/((j:ℝ)+1):ℝ)
  have sum : Summable y := by
    apply (h.summable.mul_right (1/c)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop L] with i hi
    rw [Real.norm_of_nonneg (by unfold y; positivity : 0 ≤ y i),show gap f i * (1/c) = gap f i/c by ring,le_div_iff₀ pos]
    simpa [y,div_eq_mul_inv,mul_comm] using bad i hi
  have div := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have diff := not_tendsto_nhds_of_tendsto_atTop div (∑' i, y i)
  exact diff sum.hasSum.tendsto_sum_nat

/-- Along the same subsequence, there is a level where the number of connecting words needed to
    drop linearly many states exceeds any constant multiple of the level index; A may be chosen after that level. -/
theorem Limit.simultaneous (h : Limit F a f) (K D L : ℕ) (hk : 0 < K) (hd : 0 < D) :
    ∃ i, L ≤ i ∧ ∀ A : ℕ, ∀ᶠ k in atTop, ∀ v : List (a k).α,
      Opt (a k).M (2*2^i) v → ¬ Exposes (a k).M v (2^i) K D i A := by
  obtain ⟨i,hi,less⟩ := h.valley (by positivity : (0:ℝ) < 1/((D:ℝ)*K)) L
  refine ⟨i,hi,fun A => ?_⟩
  filter_upwards [h.no_signal less A] with k bad
  exact fun _ best hit => bad (hit.signal hk hd best)

end CernyPriceLimit
