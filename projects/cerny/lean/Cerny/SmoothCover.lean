module

public import Cerny.CoverScale

/-!
# Nearly Uniform Sparse Family Covering Vertices

Average a power of the complement-neighborhood mass over shifts of an independent set S.
Near-constancy across vertices yields a family covering every vertex at roughly the
fraction of S, with small maximum internal degree inside each member.
-/

@[expose] public section

namespace CernySparseCover

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyCoverage

variable {α V I : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r e p ρ δ τ κ η : ℚ} {f : V → V} {k J K : ℕ}

theorem Scale.costs (s : Scale κ δ τ η k J) (he : e ≤ 2*(1/(J:ℚ))) :
    100*k*e ≤ η^2 ∧ 3*e ≤ τ^2 ∧ 3*e ≤ τ ∧ τ^2 ≤ δ := by
  have l : τ^2 ≤ τ := by linarith only [mul_le_mul_of_nonneg_left s.unit s.pos.le,s.pos]
  exact ⟨by linarith only [s.cost,sq_nonneg η,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) k)],
    by linarith only [s.tiny,he],by linarith only [s.tiny,he,l],l.trans s.upper⟩

theorem upper (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    (he : e ≤ 2*(1/(J:ℚ))) (hk : 0 < κ) (hp : κ ≤ p) (A : Finset V) (x : V) :
    test r G k A x ≤ incidence (close r G τ A) x * p^k + δ*p^k := by
  have non := mass_nonneg d.pos.le (G x \ A)
  have one := d.max (G x \ A)
  have pos := hk.trans_le hp
  obtain ⟨cost,_,l,_⟩ := s.costs he
  unfold test incidence
  split
  · have b := (mass_mono d.pos.le (show G x \ A ⊆ G x from sdiff_subset)).trans (hi x)
    have cmp : η ≤ δ*p^k := s.relative.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hp k) (s.pos.trans_le s.upper).le)
    linarith only [cmp,cost,mul_le_mul_of_nonneg_left s.bounded s.precision.le,
      pow_shift k non one pos.le (d.limit.trans d.total) d.error b,s.precision]
  next notClose =>
    have v := lt_of_not_ge (fun h => notClose (mem_close.mpr h))
    rw [zero_mul,zero_add]
    exact s.far non one (by linarith only [v,l,hi x,mass_diff r (G x) A,d.error])

theorem point_lower (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (pr : Nearly G r e f) (S : Finset V) (x : V) :
    let A := close r G (τ^4) S
    let T := S ∩ close r G (τ^2) A
    incidence (T.image f) x * ((1-δ)*p^k) ≤ test r G k (A.image f) x := by
  intro A T
  have te := (s.costs he).2.1
  unfold incidence test
  split
  next hx =>
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    rw [one_mul]
    exact s.near (hk.trans_le hp) hp (mass_nonneg d.pos.le _) (by
      linarith only [mem_close.mp (mem_inter.mp hq).2,pr.row q A,d.degree (f q),
        mass_diff r (G (f q)) (A.image f),te,d.error])
  rw [zero_mul]
  exact pow_nonneg (mass_nonneg d.pos.le _) _

theorem lower (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (pr : Nearly G r e f) (S : Finset V) :
    let A := close r G (τ^4) S
    (mass r S-3*δ)*p^k ≤ r * ∑ x, test r G k (A.image f) x := by
  intro A
  let T := S ∩ close r G (τ^2) A
  obtain ⟨_,te,_,td⟩ := s.costs he
  have le : mass r S ≤ mass r (T.image f) + 2*δ := by
    have a : mass r S ≤ mass r T + τ^2 := retain d s.pos S
    linarith only [a,pr.loss T,te,td,d.error]
  have h (x : V) (_ : x ∈ univ) := point_lower s d he hk hp pr S x
  dsimp only at h
  have m := mul_le_mul_of_nonneg_left (sum_le_sum h) d.pos.le
  rw [← sum_mul,← mul_assoc,integral_incidence] at m
  have q : mass r S - 3*δ ≤ mass r (T.image f) * (1-δ) := by
    linarith only [le,mul_le_mul_of_nonneg_right (d.max (T.image f)) (s.pos.trans_le s.upper).le]
  exact (mul_le_mul_of_nonneg_right q (pow_nonneg (hk.trans_le hp).le _)).trans
    (by rw [mul_assoc]; exact m)

theorem pointwise (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (S : Finset V) (F : I → V → V)
    (pr : ∀ i, Nearly G r e (F i))
    (osc : ∀ x y, avg (fun i => test r G k ((close r G (τ^4) S).image (F i)) x) ≤
      avg (fun i => test r G k ((close r G (τ^4) S).image (F i)) y) + η) (x : V) :
    let B (i : I) := close r G τ ((close r G (τ^4) S).image (F i))
    mass r S ≤ mass r (univ : Finset V) * frequency B x + 5*δ := by
  intro B
  let A (i : I) := (close r G (τ^4) S).image (F i)
  have ll : (mass r S - 3*δ)*p^k ≤ avg (fun i => r * ∑ y, test r G k (A i) y) :=
    (avg_const I _).symm.le.trans (avg_mono fun i => lower s d he hk hp (pr i) S)
  rw [avg_mul_left,avg_sum (fun i y => test r G k (A i) y)] at ll
  have row (y : V) (_ : y ∈ univ) :
      avg (fun i => test r G k (A i) y) ≤ frequency B x * p^k + δ*p^k + η := by
    refine (osc y x).trans (add_le_add ?_ le_rfl)
    rw [frequency,← avg_mul_right]
    exact avg_le_add fun i => upper s d hi he hk hp (A i) x
  have le := ll.trans (mul_le_mul_of_nonneg_left (sum_le_sum row) d.pos.le)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at le
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hp k) (s.pos.trans_le s.upper).le
  apply le_of_mul_le_mul_right _ (pow_pos (hk.trans_le hp) k)
  have tot := d.total
  unfold mass at le tot ⊢
  linarith only [le,a,s.relative,mul_le_mul_of_nonneg_right tot s.precision.le,
    mul_le_mul_of_nonneg_right tot (mul_nonneg (s.pos.trans_le s.upper).le
      (pow_nonneg (hk.trans_le hp).le k))]

def Family (r δ : ℚ) (G : V → Finset V) (S : Finset V) :=
  ∃ n : ℕ, 0 < n ∧ ∃ B : Fin n → Finset V,
    (∀ x, mass r S ≤ mass r (univ : Finset V)*frequency B x + 5*δ) ∧
    ∀ i, ∀ x ∈ B i, mass r (G x ∩ B i) ≤ 3*δ

theorem uniform (s : Scale κ δ τ η k J) (d : Data G r p e ρ 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (hk : 0 < κ) (hp : κ ≤ p) (S : Finset V)
    (pr : Preserves M G r e K) (hj : J ≤ 2*K+1)
    (one : ∀ x y, ∃ z, M.step x z = y)
    (ind : ∀ x ∈ S, ∀ y ∈ S, y ∉ G x)
    (thin : mass r (close r G (2*τ) S) ≤ mass r (close r G (τ^4) S) + δ) :
    Family r δ G S := by
  let A := close r G (τ^4) S
  obtain ⟨n,hn,w,len,osc⟩ := smooth d.pos d.total (fun x => ⟨d.degree x,hi x⟩) one
    (fun z => pr [z] (by simp)) d.error s.power s.precision s.bounded (s.costs he).1 s.steps A
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F (i : Fin n) (x : V) := M.evalFrom x (w i)
  have keep (i) : Nearly G r e (F i) := pr (w i) ((len i).trans hj)
  refine ⟨n,hn,fun i => close r G τ (A.image (F i)),pointwise s d hi he hk hp S F keep osc,?_⟩
  intro i
  apply sparse d hi (keep i) (s.costs he).2.2.1 s.upper S A (independent s.pos.le S ind) thin
  exact close_mono r G (by
    linarith only [s.pos,pow_le_of_le_one s.pos.le (show τ ≤ 1 by linarith only [s.unit])
      (by decide : 4 ≠ 0)]) S

end CernySparseCover
