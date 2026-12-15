module

public import Cerny.PairMix
public import Cerny.Exceptions
import Mathlib.Algebra.BigOperators.Field

/-!
# Joint Distribution of Near-Neighborhood-Avoiding Weights

Assign each vertex x a weight in [0, 1] and define pairwise overlap as the average product.
Diagonal overlaps are at least the independent-set fraction, and few merge edges incident
to any vertex have large overlap.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernySparseCover CernyCoverage

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r e p ρ δ τ κ η γ : ℚ} {k J K : ℕ}

def overlap (u : I → V → ℚ) (x y : V) := avg fun i => u i x * u i y

def weight (r : ℚ) (G : V → Finset V) (k : ℕ) (b : ℚ) (A : I → Finset V) (i : I) (x : V) :=
  test r G k (A i) x / b

omit [Nonempty I] [Fintype V] in
theorem rescale (r : ℚ) (G : V → Finset V) (k : ℕ) (b : ℚ) (A : I → Finset V) (x y : V) :
    overlap (weight r G k b A) x y = moment₂ r k A (G x) (G y) / b^2 := by
  unfold overlap weight test moment₂
  simp_rw [div_mul_div_comm,← sq b]
  unfold avg
  rw [← sum_div,div_right_comm]

omit [Nonempty I] [Fintype I] in
private theorem whole (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (A : I → Finset V) (i : I) (x : V) :
    let u := weight r G k ((1+δ)*p^k) A
    0 ≤ u i x ∧ u i x ≤ 1 ∧ u i x ≤ incidence (close r G τ (A i)) x + δ := by
  intro u
  have dp := s.pos.trans_le s.upper
  have pos := hk.trans_le hp
  have b : 0 < (1+δ)*p^k := by positivity
  have a := upper s d hi he hk hp (A i) x
  have up : incidence (close r G τ (A i)) x ≤ 1 := by unfold incidence; split <;> norm_num
  have low : 0 ≤ incidence (close r G τ (A i)) x := by unfold incidence; split <;> norm_num
  unfold u weight
  refine ⟨div_nonneg (pow_nonneg (mass_nonneg d.pos.le _) _) b.le,
    (div_le_one b).mpr ?_,(div_le_iff₀ b).mpr ?_⟩
  · linarith only [a,mul_le_mul_of_nonneg_right up (pow_pos pos k).le]
  · linarith only [a,mul_nonneg (add_nonneg low dp.le) (mul_nonneg dp.le (pow_pos pos k).le)]

omit [Nonempty I] [Fintype I] in
private theorem integral (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (he : e ≤ 2*(1/(J:ℚ))) (hk : 0 < κ) (hp : κ ≤ p)
    (S : Finset V) (F : I → V → V) (pr : ∀ i, Nearly G r e (F i)) (i : I) :
    let A (i : I) := (close r G (τ^4) S).image (F i)
    let u := weight r G k ((1+δ)*p^k) A
    mass r S - 6*δ ≤ r * ∑ x, u i x * u i x := by
  intro A u
  let T := S ∩ close r G (τ^2) (close r G (τ^4) S)
  have dp := s.pos.trans_le s.upper
  have pos := hk.trans_le hp
  have b : 0 < (1+δ)*p^k := by positivity
  have le : mass r S ≤ mass r (T.image (F i)) + 2*δ := by
    have a : mass r S ≤ mass r T + τ^2 := retain d s.pos S
    obtain ⟨_,te,_,td⟩ := s.costs he
    linarith only [a,(pr i).loss T,te,td,d.error]
  have row (x : V) (_ : x ∈ univ) :
      incidence (T.image (F i)) x * (1-4*δ) ≤ u i x * u i x := by
    have h : incidence (T.image (F i)) x * ((1-δ)*p^k) ≤ test r G k (A i) x :=
      point_lower s d he hk hp (pr i) S x
    unfold incidence at h ⊢
    split at h
    next mem =>
      rw [ite_eq_left mem,one_mul]
      have l : 1-2*δ ≤ u i x := by
        apply (le_div_iff₀ b).mpr
        linarith only [h,mul_nonneg (sq_nonneg δ) (pow_pos pos k).le]
      linarith only [l,sq_nonneg (u i x - 1)]
    next miss =>
      rw [ite_eq_right miss,zero_mul]
      exact mul_self_nonneg _
  have v := mul_le_mul_of_nonneg_left (sum_le_sum row) d.pos.le
  rw [← sum_mul,← mul_assoc,integral_incidence] at v
  linarith only [v,le,mul_le_mul_of_nonneg_right (d.max (T.image (F i))) dp.le]

private theorem diagonal (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (he : e ≤ 2*(1/(J:ℚ))) (hk : 0 < κ) (hp : κ ≤ p)
    (S : Finset V) (F : I → V → V) (pr : ∀ i, Nearly G r e (F i))
    (one : ∀ x y, ∃ z, M.step x z = y) :
    let A (i : I) := (close r G (τ^4) S).image (F i)
    let u := weight r G k ((1+δ)*p^k) A
    (∀ z x y, |overlap u x y - overlap u (M.step x z) (M.step y z)| ≤ δ) →
    ∀ x, mass r S ≤ mass r (univ : Finset V)*overlap u x x + 7*δ := by
  intro A u move x
  have totalBound : mass r S - 6*δ ≤ avg (fun i => r * ∑ y, u i y * u i y) :=
    (avg_const I _).symm.le.trans (avg_mono fun i => integral s d he hk hp S F pr i)
  rw [avg_mul_left,avg_sum (fun i y => u i y*u i y)] at totalBound
  have row (y : V) (_ : y ∈ univ) : overlap u y y ≤ overlap u x x + δ := by
    obtain ⟨z,hz⟩ := one y x
    have l := move z y y
    rw [hz] at l
    linarith only [(abs_le.mp l).2]
  have a := totalBound.trans (mul_le_mul_of_nonneg_left (sum_le_sum row) d.pos.le)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at a
  change mass r S - 6*δ ≤ mass r (univ : Finset V) * _ at a
  linarith only [a,mul_le_mul_of_nonneg_right d.total (s.pos.trans_le s.upper).le]

structure Pattern (M : DFA α V) (G : V → Finset V) (r δ γ : ℚ) (S : Finset V)
    (u : I → V → ℚ) (E : V → Finset V) : Prop where
  unit : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1
  move : ∀ z x y, |overlap u x y - overlap u (M.step x z) (M.step y z)| ≤ δ
  diag : ∀ x, mass r S ≤ mass r (univ : Finset V)*overlap u x x + 7*δ
  row : ∀ x, mass r (E x)*γ ≤ 3*δ
  symm : ∀ x y, y ∈ G x → x ∈ G y → y ∈ E x → x ∈ E y
  edge : ∀ x y, y ∈ G x → y ∉ E x → overlap u x y ≤ γ + 2*δ

theorem pattern (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (S : Finset V)
    (pr : Preserves M G r e K) (hj : J ≤ 2*K+1)
    (one : ∀ x y, ∃ z, M.step x z = y)
    (ind : ∀ x ∈ S, ∀ y ∈ S, y ∉ G x)
    (thin : mass r (close r G (2*τ) S) ≤ mass r (close r G (τ^4) S) + δ) (γ : ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ (u : Fin n → V → ℚ) (E : V → Finset V), Pattern M G r δ γ S u E := by
  let B := close r G (τ^4) S
  have cap : 200*(k:ℚ)*e ≤ η^2 := by
    linarith only [s.cost,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) k)]
  obtain ⟨n,hn,w,len,osc⟩ := smooth_pair d hi
    (fun z => pr [z] (by simp)) s.precision s.bounded cap s.steps B
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F (i : Fin n) (x : V) := M.evalFrom x (w i)
  let A (i : Fin n) := B.image (F i)
  let b := (1+δ)*p^k
  let u := weight r G k b A
  let H (i : Fin n) := close r G τ (A i)
  have dp := s.pos.trans_le s.upper
  have pos := hk.trans_le hp
  have bp : 0 < b := by unfold b; positivity
  have keep (i) : Nearly G r e (F i) := pr (w i) ((len i).trans hj)
  have val (i) (x : V) : 0 ≤ u i x ∧ u i x ≤ 1 ∧ u i x ≤ incidence (H i) x + δ :=
    whole s d hi he hk hp A i x
  have move (z) (x y : V) :
      |overlap u x y - overlap u (M.step x z) (M.step y z)| ≤ δ := by
    unfold u
    rw [rescale,rescale,← sub_div,abs_div,abs_of_pos (pow_pos bp 2),div_le_iff₀ (pow_pos bp 2)]
    have ab : κ^k ≤ b := (pow_le_pow_left₀ hk.le hp k).trans (by
      unfold b
      linarith only [mul_pos dp (pow_pos pos k)])
    exact (osc z x y).trans (s.double.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos hk k).le ab 2) dp.le))
  have internal (i) : ∀ x ∈ H i, mass r (G x ∩ H i) ≤ 3*δ := by
    apply sparse d hi (keep i) (s.costs he).2.2.1 s.upper S B (independent s.pos.le S ind) thin
    exact close_mono r G (by
      linarith only [s.pos,pow_le_of_le_one s.pos.le (show τ ≤ 1 by linarith only [s.unit])
        (by decide : 4 ≠ 0)]) S
  refine ⟨n,hn,u,avoid H G γ,fun i x => ⟨(val i x).1,(val i x).2.1⟩,move,
    diagonal s d he hk hp S F keep one move,few d.pos.le dp.le internal,?_,?_⟩
  · intro x y _ hxy h
    have eq : together H y x = together H x y := by
      unfold together
      simp_rw [mul_comm (incidence _ y)]
    exact mem_filter.mpr ⟨hxy,eq.symm ▸ (mem_filter.mp h).2⟩
  intro x y edge off
  have small : together H x y ≤ γ := not_lt.mp fun h => off (mem_filter.mpr ⟨edge,h⟩)
  apply le_trans _ (add_le_add small (le_refl (2*δ)))
  apply avg_le_add
  intro i
  have a := val i x
  have c := val i y
  have pn : 0 ≤ incidence (H i) x := by unfold incidence; split <;> norm_num
  have up : incidence (H i) x ≤ 1 := by unfold incidence; split <;> norm_num
  linarith only [mul_le_mul_of_nonneg_right a.2.2 c.1,mul_le_mul_of_nonneg_left c.2.2 pn,
    mul_le_mul_of_nonneg_right c.2.1 dp.le,mul_le_mul_of_nonneg_right up dp.le]

end CernyPairCover
