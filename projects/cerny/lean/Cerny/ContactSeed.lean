module

public import Cerny.ContactSmooth
public import Cerny.ContactReturn
import Mathlib.Algebra.BigOperators.Field

/-!
# Constructing Intersection-Testing Samples from an Independent Set

Collect vertices mostly avoiding the neighborhood of an independent set S into A, and
vertices mostly avoiding the neighborhood of A into B. Short-word images of B form the samples.
When power means on images of A align, images of B cover any target set nearly uniformly.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernySparseCover CernyCoverage CernyOnset CernyResolution

variable {τ η : ℚ} {k : ℕ} {S : Finset V}

def first (r : ℚ) (G : V → Finset V) (τ : ℚ) (S : Finset V) :=
  CernySparseCover.close r G (τ^4) S

def seed (r : ℚ) (G : V → Finset V) (τ : ℚ) (S : Finset V) :=
  CernySparseCover.close r G τ (first r G τ S)

structure Source (M : DFA α V) (r p e τ η : ℚ) (k J : ℕ) (G : V → Finset V) (S : Finset V) : Prop where
  data : Data G r p e ((1/(J:ℚ))^2) 0
  pr : Preserves M G r e (resolution J)
  high : ∀ x, mass r (G x) ≤ p+e
  err : e ≤ 2*(1/(J:ℚ))
  deg : CernyOnset.lower ≤ p
  scale : Scale CernyOnset.lower error τ η k J
  thin : mass r (CernySparseCover.close r G (2*τ) S) ≤ mass r (first r G τ S)+error
  ind : ∀ x ∈ S, ∀ y ∈ S, y ∉ G x

local notation "A₀" => first r G τ S
local notation "B₀" => seed r G τ S

variable {f : V → V}

theorem lower_pos : 0 < CernyOnset.lower := by norm_num [CernyOnset.lower,CernyOnset.precision]

theorem Source.small (h : Source M r p e τ η k J G S) : e ≤ error := by
  obtain ⟨_,b,_,u⟩ := h.scale.costs h.err
  linarith only [b,u,h.data.error]

theorem Source.enough (h : Source M r p e τ η k J G S) :
    mass r S ≤ mass r B₀ + error := by
  have b := retain h.data h.scale.pos S
  have sub : S ∩ CernySparseCover.close r G (τ^2) A₀ ⊆ B₀ := inter_subset_right.trans
    (close_mono r G (by linarith only [mul_le_mul_of_nonneg_left h.scale.unit h.scale.pos.le,
      h.scale.pos]) A₀)
  unfold first at sub
  linarith only [b,mass_mono h.data.pos.le sub,(h.scale.costs h.err).2.2.2]

theorem Source.sparse (h : Source M r p e τ η k J G S) (near : Nearly G r e f)
    (x : V) (hx : x ∈ (B₀).image f) :
    mass r (G x ∩ (B₀).image f) ≤ 4*error := by
  have ni : Nearly G r e id := h.pr [] (by simp)
  have bd : ∀ q ∈ B₀, mass r (G q ∩ B₀) ≤ 3*error := by
    have w := CernySparseCover.sparse h.data h.high ni (h.scale.costs h.err).2.2.1
      h.scale.upper S A₀ (independent h.scale.pos.le S h.ind) h.thin
      (close_mono r G (by
        linarith only [h.scale.pos,pow_le_of_le_one h.scale.pos.le
          (by linarith only [h.scale.unit]) (by decide : 4 ≠ 0)]) S)
    simpa only [image_id,seed] using w
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  linarith only [near.row q B₀,bd q hq,h.small]

theorem Source.test_bound (h : Source M r p e τ η k J G S) (near : Nearly G r e f)
    (y : V) :
    test r G k ((A₀).image f) y ≤
      (incidence ((B₀).image f) y + incidence (univ \ univ.image f) y + 2*error)*p^k := by
  have d := h.data
  have pos := lower_pos.trans_le h.deg
  have tiny : η ≤ error*p^k := h.scale.relative.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lower_pos.le h.deg k)
      (by norm_num [error]))
  have up := upper h.scale h.data h.high h.err lower_pos h.deg
  by_cases hit : y ∈ univ.image f
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hit
    have dom : incidence B₀ x ≤ incidence ((B₀).image f) (f x) := by
      unfold incidence
      split
      · next hx => rw [ite_eq_left (mem_image_of_mem _ hx)]
      split <;> norm_num
    have inc : 0 ≤ incidence (univ \ univ.image f) (f x) := by unfold incidence; split <;> norm_num
    have shift : mass r (G (f x) \ (A₀).image f) ≤ mass r (G x \ A₀) + 4*e := by
      linarith only [reverse_row h.data h.high near x A₀,h.high (f x),d.degree x,
        mass_diff r (G (f x)) ((A₀).image f),mass_diff r (G x) A₀]
    have diff := pow_shift k (mass_nonneg d.pos.le _) (d.max _) (mass_nonneg d.pos.le _)
      (d.max _) (show 0 ≤ 4*e by linarith only [d.error]) shift
    have point : test r G k A₀ x ≤ incidence B₀ x*p^k + error*p^k := up A₀ x
    unfold test at point ⊢
    linarith only [diff,point,(h.scale.costs h.err).1,
      mul_le_mul_of_nonneg_left h.scale.bounded h.scale.precision.le,tiny,h.scale.precision,
      mul_le_mul_of_nonneg_right dom (pow_pos pos k).le,mul_nonneg inc (pow_pos pos k).le]
  have q : y ∈ univ \ univ.image f := mem_sdiff.mpr ⟨mem_univ _,hit⟩
  have c : incidence (CernySparseCover.close r G τ ((A₀).image f)) y ≤
      incidence ((B₀).image f) y + incidence (univ \ univ.image f) y + error := by
    unfold incidence
    rw [ite_eq_left q]
    unfold error
    split_ifs <;> norm_num
  linarith only [up ((A₀).image f) y,mul_le_mul_of_nonneg_right c (pow_pos pos k).le]

omit [Fintype V] in
theorem mass_incidence (r : ℚ) (A U : Finset V) :
    r * ∑ x ∈ U, incidence A x = mass r (U ∩ A) := by
  simp [incidence,mass,sum_ite_mem]

theorem Source.integral (h : Source M r p e τ η k J G S) (near : Nearly G r e f)
    (U : Finset V) :
    r * ∑ y ∈ U, test r G k ((A₀).image f) y ≤ (mass r (U ∩ (B₀).image f)+3*error)*p^k := by
  have up := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := U) fun y _ => h.test_bound near y) h.data.pos.le
  rw [← sum_mul,← mul_assoc,sum_add_distrib,sum_add_distrib,mul_add,mul_add,
    mass_incidence,mass_incidence,sum_const,nsmul_eq_mul,← mul_assoc] at up
  have lost : mass r (univ \ univ.image f) ≤ error := by
    have q := mass_diff r univ (univ.image f)
    rw [univ_inter] at q
    linarith only [near.loss univ,q,h.small]
  refine up.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos (lower_pos.trans_le h.deg) k).le)
  change mass r (U ∩ (B₀).image f)+_+mass r U*(2*error) ≤ _
  linarith only [(mass_mono h.data.pos.le (inter_subset_right (s₁ := U))).trans lost,
    mul_le_mul_of_nonneg_right (h.data.max U) (show 0 ≤ error by norm_num [error])]

theorem Source.spread (h : Source M r p e τ η k J G S)
    (T : I → V → V) (near : ∀ i, Nearly G r e (T i))
    (osc : ∀ x y, avg (fun i => test r G k ((A₀).image (T i)) x) ≤
      avg (fun i => test r G k ((A₀).image (T i)) y)+η) :
    Spread r (mass r S) (1/10^70) (fun i => (B₀).image (T i)) := by
  have d := h.data
  let H := fun x => avg (fun i => test r G k ((A₀).image (T i)) x)
  have l : (mass r S-3*error)*p^k ≤ r * ∑ x, H x := by
    unfold H
    rw [← avg_sum (fun i x => test r G k ((A₀).image (T i)) x),← avg_mul_left]
    exact (avg_const I _).symm.le.trans
      (avg_mono fun i => CernySparseCover.lower h.scale d h.err lower_pos h.deg (near i) S)
  have tiny : η ≤ error*p^k := h.scale.relative.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lower_pos.le h.deg k) (by norm_num [error]))
  have per (y) : (mass r S-4*error)*p^k ≤ μ*H y := by
    have g := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => osc x y) d.pos.le
    change r*(∑ x, H x) ≤ r*(∑ _ : V, (H y + η)) at g
    rw [sum_const,nsmul_eq_mul,← mul_assoc] at g
    change _ ≤ μ*(H y + η) at g
    linarith only [l,g,tiny,mul_le_mul_of_nonneg_right d.total h.scale.precision.le]
  intro U
  have q := mul_le_mul_of_nonneg_left (sum_le_sum (s := U) fun y _ => per y) d.pos.le
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum,mul_left_comm r] at q
  have u : r * ∑ y ∈ U, H y ≤ (avg (fun i => mass r (U ∩ (B₀).image (T i)))+3*error)*p^k := by
    have high := avg_mono fun i => h.integral (near i) U
    rw [avg_mul_left,avg_mul_right,avg_add,avg_const] at high
    unfold avg at high
    unfold H avg
    rw [← sum_div,sum_comm]
    exact high
  have pos := pow_pos (lower_pos.trans_le h.deg) k
  apply le_of_mul_le_mul_right _ pos
  change mass r U * ((mass r S-4*error)*p^k) ≤ μ*(r*∑ y ∈ U, H y) at q
  unfold error at *
  linarith only [mul_le_mul_of_nonneg_left u (mass_nonneg d.pos.le (univ : Finset V)),q,
    mul_le_mul_of_nonneg_right d.total pos.le,mul_le_mul_of_nonneg_right (d.max U) pos.le,pos]

end CernyContact
