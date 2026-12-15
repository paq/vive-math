module

public import Cerny.BlockBasis
public import Cerny.Saddle
import Mathlib.Tactic.FieldSimp

/-!
# Dual condition for a common probability distribution over all preimages

Once weights on preimages are specified in advance, a separate word may be chosen for each weighting.
We apply the finite minimax theorem to assemble a single distribution from the resulting words.
-/

@[expose] public section

namespace CernyBlockGame

open Finset CernyRanks CernyReturn CernyScale CernyOverlay CernyRandomBlocks
open CernyFixedReduction CernyFixedDepth CernyPriceIteration
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (v : List α) (t : ℕ) (d : ℝ)
local notation "n" => Fintype.card Q
local notation "X" => states M v

def Admits := ∃ P : Mix α, Short P t ∧ Covers M v P d

def Weighted := ∀ a : Q → ℝ, (∀ p, 0 ≤ a p) →
  ∃ w : List α, w.length ≤ t ∧ d * ∑ p ∈ X, a p ≤ ∑ p ∈ broken M v w, a p

private theorem score (a : Q → ℝ) (w : List α) :
    (∑ p ∈ X, a p * hit M v w p) = ∑ p ∈ broken M v w, a p := by
  simp [hit,broken, sum_filter]
  exact sum_congr rfl fun p hp => by simp [hp]

variable {M v t d}

theorem Admits.weighted (h : Admits M v t d) : Weighted M v t d := by
  obtain ⟨P,s,c⟩ := h
  intro a ha
  have m : d * ∑ p ∈ X, a p ≤ P.mean (fun w => ∑ p ∈ broken M v w, a p) := by
    simp_rw [← score]
    rw [← Mix.sum P X (fun p w => a p * hit M v w p), mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [Mix.mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left (c p hp) (ha p)
  obtain ⟨w,hw,good⟩ := extract m
  exact ⟨w,s w hw,good⟩

/-- Finiteness of the alphabet is not needed; we use shortest representatives of the same action. -/
theorem Weighted.admits (h : Weighted M v t d) : Admits M v t d := by
  obtain ⟨R,_,rep⟩ := CernyProfile.representatives M
  let W := R.filter (fun w => w.length ≤ t)
  have : Nonempty ↥W := by
    obtain ⟨z,hz,le,_⟩ := rep []
    exact ⟨⟨z,mem_filter.mpr ⟨hz,le.trans (Nat.zero_le _)⟩⟩⟩
  let g (w : ↥W) (p : Q) := if p ∈ X then d - hit M v w.val p else 0
  have win : ∀ a : Q → ℝ, (∀ p, 0 ≤ a p) → (∀ p, a p ≤ 1) →
      ∃ z : ↥W, (∑ p, (a p - 0) * g z p) ≤ 0 := by
    intro a ha _
    obtain ⟨w,lw,b⟩ := h a ha
    obtain ⟨z,hz,le,same⟩ := rep w
    let u : ↥W := ⟨z,mem_filter.mpr ⟨hz,le.trans lw⟩⟩
    have eq : broken M v z = broken M v w := by
      simp [broken,load,DFA.evalFrom_of_append,same]
    refine ⟨u,?_⟩
    simp only [g,sub_zero,mul_ite,mul_zero,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,score,u,eq]
    exact sub_nonpos.mpr ((mul_comm ..).le.trans b)
  obtain ⟨r,nonneg,tot,ok⟩ :=
    CernySaddle.mix g (fun _ => 0) (B := 1) zero_lt_one win
  let f (z : List α) := if h : z ∈ W then r ⟨z,h⟩ else 0
  have fi (z : ↥W) : f z.val = r z := by simp [f,z.property]
  have mass : ∑ z ∈ W, f z = 1 := by
    rw [sum_subtype W (p := fun z => z ∈ W) (fun _ => Iff.rfl)]
    simpa only [fi] using tot
  let P : Mix α := ⟨W,f,fun z hz => by simpa [f,hz] using nonneg ⟨z,hz⟩,mass⟩
  refine ⟨P,fun z hz => (mem_filter.mp hz).2,?_⟩
  intro p hp
  have a := ok (fun y => if y = p then 1 else 0)
    (by intro y; split <;> norm_num) (by intro y; split <;> norm_num)
  simp only [sub_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    g,hp,mul_sub,sum_sub_distrib,← sum_mul,tot,one_mul] at a
  change d ≤ ∑ z ∈ W, f z * hit M v z p
  rw [sum_subtype W (p := fun z => z ∈ W) (fun _ => Iff.rfl)]
  simp only [fi]
  exact sub_nonpos.mp a

theorem dual : Admits M v t d ↔ Weighted M v t d :=
  ⟨Admits.weighted,Weighted.admits⟩

/-- Specifying a single preimage requires at most n−1 steps. -/
theorem witness (hs : Sync M) (sc : Strong α Q M) (many : 2 ≤ (X).card)
    {p : Q} (hp : p ∈ X) :
    ∃ w : List α, w.length ≤ n-1 ∧ p ∈ broken M v w := by
  obtain ⟨P,_,l,law⟩ := CernyBlockBasis.all_sets hs sc many
  let B := univ.filter (fun x => M.evalFrom x v = p)
  obtain ⟨w,hw,h⟩ := extract (law B)
  refine ⟨w,l w hw,mem_filter.mpr ⟨hp,?_⟩⟩
  have ne : (CernyTrace.pre M X B w).card ≠ 1 := by
    by_contra no
    have pos : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨M.start⟩
    rw [ite_eq_right (not_not.mpr no)] at h
    exact (not_le.mpr (by positivity : 0 < 1/(n:ℝ))) h
  simpa [CernyTrace.pre,B,load,DFA.evalFrom_of_append] using ne

omit [Fintype Q] in
private theorem guarantee (A : Finset Q) (f : List α → Finset Q)
    (sub : ∀ w, f w ⊆ A) (many : 2 ≤ A.card)
    (two : ∀ w, (f w).Nonempty → 2 ≤ (f w).card)
    (one : ∀ p ∈ A, ∃ w : List α, w.length ≤ t ∧ p ∈ f w)
    (a : Q → ℝ) (ha : ∀ p, 0 ≤ a p) :
    ∃ w : List α, w.length ≤ t ∧
      1/((A.card:ℝ)-1) * ∑ p ∈ A, a p ≤ ∑ p ∈ f w, a p := by
  let b := 1/((A.card:ℝ)-1) * ∑ p ∈ A, a p
  have m : 2 ≤ (A.card:ℝ) := by exact_mod_cast many
  have pos : 0 < (A.card:ℝ)-1 := by linarith
  have eq : ((A.card:ℝ)-1)*b = ∑ p ∈ A, a p := by unfold b; field_simp
  have ge : 0 ≤ b := mul_nonneg (by positivity) (sum_nonneg fun p _ => ha p)
  by_contra! bad
  have bound (p : Q) (hp : p ∈ A) : a p ≤ b := by
    obtain ⟨w,l,hit⟩ := one p hp
    exact (single_le_sum (fun i _ => ha i) hit).trans (bad w l).le
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨w,l,hit⟩ := one p hp
  have cnt : ((A \ f w).card:ℝ) + 2 ≤ A.card := by
    have c := two w ⟨p,hit⟩
    rw [card_sdiff_of_subset (sub w)]
    exact_mod_cast show A.card - (f w).card + 2 ≤ A.card by omega
  have rest : ∑ p ∈ A \ f w, a p ≤ ((A \ f w).card:ℝ)*b := by
    simpa using sum_le_sum (s := A \ f w) (fun p hp => bound p (mem_sdiff.mp hp).1)
  have u : ∑ p ∈ f w, a p < b := bad w l
  linarith only [u,rest,sum_sdiff (f := a) (sub w),eq,mul_le_mul_of_nonneg_right cnt ge]

theorem universal (hs : Sync M) (sc : Strong α Q M) (many : 2 ≤ (X).card) :
    Admits M v (n-1) (1/(((X).card:ℝ)-1)) := by
  apply Weighted.admits
  exact guarantee X (broken M v) (fun _ => filter_subset ..) many
    (at_least_two M v) (fun _ hp => witness hs sc many hp)

/-- Having an average collapse rate on the order of the harmonic series at each level suffices. The required length
    coefficient may depend on the level index, and the condition does not require a lower bound on the success probability of individual blocks. -/
theorem probabilistic (h : ∀ j : ℕ, 0 < j → ∃ c : ℝ, 0 < c ∧
    ∀ i : ℕ, ∃ (A : ℝ) (N : ℕ),
      ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
        Strong α Q M → Sync M → N ≤ Fintype.card Q →
        ∀ v, Opt M (2*(j*2^i)) v → Fintype.card Q < j * rest M v →
        ∃ P : Mix α, P.length ≤ A*(Fintype.card Q:ℝ)^2 ∧
          c/((i:ℝ)+1)*(states M v).card ≤ ∑ p ∈ states M v, P.mean fun w => hit M v w p) :
    Subcubic All.{u,v} := by
  apply reduction
  apply harmonic
  intro j hj
  obtain ⟨c,hc,test⟩ := h j hj
  refine ⟨c/(2*j),by positivity,?_⟩
  intro i
  obtain ⟨A,N,T⟩ := test i
  refine ⟨((j*2^i:ℕ):ℝ)*A,N,?_⟩
  intro α Q _ _ M sc hs size v best high
  obtain ⟨P,l,p⟩ := T M sc hs size v best high
  rw [expectation] at p
  have rank : (Fintype.card Q:ℝ) ≤ (j:ℝ)*(states M v).card := by
    unfold rest at high
    exact_mod_cast high.le.trans (Nat.mul_le_mul_left j (Nat.sub_le ..))
  apply CernyRandomBlocks.signal (P := P) best
  · refine le_trans ?_ p
    calc
      _ ≤ 2*(c/(2*j)/((i:ℝ)+1))*((j:ℝ)*(states M v).card) :=
        mul_le_mul_of_nonneg_left rank (by positivity)
      _ = _ := by field_simp
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left l (by positivity)

end CernyBlockGame
