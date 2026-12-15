module

public import Cerny.SparseCover

/-!
# Neighborhood Thresholds Chosen Independently of State Count

Fix a density lower bound κ and tolerance δ. After choosing finitely many exponent-threshold
pairs (k, τ), fix the precision J. In every graph, at least one pair keeps the mass of
vertices between τ⁴ and 2τ at most δ.
-/

@[expose] public section

namespace CernySparseCover

open Finset CernyExpansion CernyOscillation

structure Scale (κ δ τ η : ℚ) (k J : ℕ) : Prop where
  pos : 0 < τ
  upper : τ ≤ δ
  unit : τ ≤ 1/2
  tiny : 6*(1/(J:ℚ)) ≤ τ^2
  power : 0 < k
  low : 2 ≤ δ*k*τ
  high : 2*k*τ^2 ≤ δ*κ
  precision : 0 < η
  bounded : η ≤ 1
  relative : η ≤ δ*κ^k
  double : η ≤ δ*(κ^k)^2
  cost : 400*k*(1/(J:ℚ)) ≤ η^2
  steps : 32 < J*η^2

variable {δ κ τ η a p e x : ℚ} {k J : ℕ}

private theorem choose (d : 0 < δ) (hd : δ ≤ 1) (b : 0 < κ) (hb : κ ≤ 1) (ha : 0 < a) :
    ∃ τ η : ℚ, ∃ k J₀ : ℕ, 2*τ ≤ a ∧ 0 < τ ∧ ∀ J ≥ J₀, Scale κ δ τ η k J := by
  let v := min (min δ (δ^2*κ/4)) (min (1/2) (a/2))
  have vp : 0 < v := by unfold v; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(δ*v))
  have kp : 0 < (k:ℚ) := lt_trans (by positivity) hk
  let τ := 2/(δ*k)
  have tp : 0 < τ := by unfold τ; positivity
  have tv : τ ≤ v := by
    rw [show τ = 2/(δ*k) by rfl,div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < δ*v)).mp hk]
  have eq : δ*k*τ = 2 := by unfold τ; field_simp
  unfold v at tv
  simp only [le_min_iff] at tv
  obtain ⟨⟨small,narrow⟩,half,top⟩ := tv
  let η := δ*(κ^k)^2
  have pos : 0 < η := by unfold η; positivity
  have ub : η ≤ 1 := (mul_le_of_le_one_right d.le (pow_le_one₀ (pow_nonneg b.le _) (pow_le_one₀ b.le hb))).trans hd
  obtain ⟨J₀,limit⟩ := exists_nat_gt (max (6/τ^2) ((400*k+32)/η^2))
  refine ⟨τ,η,k,J₀,by linarith,tp,?_⟩
  intro J hJ
  obtain ⟨t,u⟩ := max_lt_iff.mp (limit.trans_le (Nat.cast_le.mpr hJ))
  have jp : 0 < (J:ℚ) := lt_trans (by positivity) t
  have h := (div_lt_iff₀ (show 0 < η^2 by positivity)).mp u
  refine ⟨tp,small,half,?_,Nat.cast_pos.mp kp,eq.ge,?_,pos,ub,?_,le_rfl,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ jp]
    linarith only [(div_lt_iff₀ (show 0 < τ^2 by positivity)).mp t]
  · apply le_of_mul_le_mul_left _ d
    linarith only [narrow,congrArg (· * τ) eq]
  · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (pow_nonneg b.le _)
      (pow_le_one₀ b.le hb) (by decide : 2 ≠ 0)) d.le
  · rw [← mul_div_assoc,div_le_iff₀ jp]
    linarith only [h]
  · linarith only [h,kp]

private theorem bands (d : 0 < δ) (hd : δ ≤ 1) (b : 0 < κ) (hb : κ ≤ 1)
    (ha : 0 < a) (n : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ F : ℚ → ℚ, Monotone F → (∀ x, 0 ≤ F x) →
      (∀ τ η k, Scale κ δ τ η k J → 2*τ ≤ a → F (τ^4) + δ < F (2*τ)) →
      (n:ℚ)*δ ≤ F a := by
  induction n generalizing a with
  | zero => exact ⟨0,fun _ _ _ _ nn _ => by simpa using nn a⟩
  | succ n ih =>
    obtain ⟨τ,η,k,J₁,l,pos,sc⟩ := choose d hd b hb ha
    obtain ⟨J₂,ind⟩ := ih (show 0 < τ^4 by positivity)
    refine ⟨max J₁ J₂,?_⟩
    intro J hj F mono nn wide
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
    have le : τ^4 ≤ a := by
      have q := (sc J h₁).unit
      linarith only [pos,l,pow_le_of_le_one pos.le (show τ ≤ 1 by linarith) (by decide : 4 ≠ 0)]
    have h := ind J h₂ F mono nn (fun t e p h v => wide t e p h (v.trans le))
    rw [Nat.cast_succ]
    linarith only [h,wide τ η k (sc J h₁) l,mono l]

theorem select (d : 0 < δ) (hd : δ ≤ 1) (b : 0 < κ) (hb : κ ≤ 1) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ F : ℚ → ℚ, Monotone F → (∀ x, 0 ≤ F x) → F 1 ≤ 1 →
      ∃ τ η : ℚ, ∃ k : ℕ, Scale κ δ τ η k J ∧ F (2*τ) ≤ F (τ^4) + δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨J₀,ind⟩ := bands d hd b hb (by norm_num : (0:ℚ) < 1) n
  refine ⟨J₀,?_⟩
  intro J hj F mono nn up
  by_contra! wide
  linarith only [(div_lt_iff₀ d).mp hn,up,ind J hj F mono nn (fun t e k h _ => wide t e k h)]

theorem Scale.near (s : Scale κ δ τ η k J) (hp : 0 < p)
    (lower : κ ≤ p) (hx : 0 ≤ x) (eq : p ≤ x + 2*τ^2) :
    (1-δ)*p^k ≤ x^k := by
  by_cases le : p ≤ x
  · linarith only [pow_le_pow_left₀ hp.le le k, mul_pos (s.pos.trans_le s.upper) (pow_pos hp k)]
  have h := pow_shift k (by norm_num : (0:ℚ) ≤ 1) le_rfl
    (div_nonneg hx hp.le) ((div_le_one hp).mpr (not_le.mp le).le)
    (show 0 ≤ 2*τ^2/p by positivity) (by rw [← add_div,one_le_div hp]; exact eq)
  rw [one_pow,div_pow,← mul_div_assoc] at h
  have top : k*(2*τ^2)/p ≤ δ := (div_le_iff₀ hp).mpr (by
    linarith only [s.high,mul_le_mul_of_nonneg_left lower (s.pos.trans_le s.upper).le])
  apply (le_div_iff₀ (pow_pos hp k)).mp
  linarith only [h,top]

theorem Scale.far (s : Scale κ δ τ η k J) (hx : 0 ≤ x) (hu : x ≤ 1)
    (le : x+τ/2 ≤ p) : x^k ≤ δ*p^k := by
  have d := s.pos.trans_le s.upper
  have a : (1+τ/2)*x ≤ p := by
    linarith only [le,mul_le_mul_of_nonneg_left hu s.pos.le]
  have b : 1 ≤ δ*(1+τ/2)^k := by
    linarith only [d,s.low,mul_le_mul_of_nonneg_left (one_add_mul_le_pow
      (by linarith only [s.pos] : (-2:ℚ) ≤ τ/2) k) d.le]
  have up := pow_le_pow_left₀ (mul_nonneg (by linarith only [s.pos]) hx) a k
  rw [mul_pow] at up
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg hx k),
    mul_le_mul_of_nonneg_left up d.le]

end CernySparseCover
