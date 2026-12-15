module

public import Cerny.Balance
public import Cerny.HardWord
public import Cerny.Dual

/-!
# Antichains of preimages under short words

Suppose synchronization requires at least n³/K letters. Then for a common word w
there are many small preimages. If the automaton is strongly connected, pulling back each
preimage by short words yields an antichain. Using several preimages simultaneously gives
the same conclusion by counting how many sets contain each point.
-/

@[expose] public section

namespace CernyProfile

open Finset CernyReturn
open scoped Classical
noncomputable section

variable {α Q : Type*} [Fintype Q] (M : DFA α Q)

/-- Bound the change in weight on a preimage by the length of the prepended word. -/
def Balanced (K : ℕ) (x : Q → ℝ) (w : List α) (q : Q) : Prop :=
  ∀ u : List α, 4*K*u.length ≤ Fintype.card Q ^ 2 →
    (push M w (push M u x) q - push M w x q)^2 * (Fintype.card Q : ℝ)^2 ≤
      (balanceBound K : ℝ) * u.length

/-- From a length lower bound on all reset words, choose initial weights and a single word w. -/
theorem slow_balance (hs : Sync M) (K : ℕ) (hk : 1 ≤ K)
    (slow : ∀ v : List α, (∃ q, ∀ p, M.evalFrom p v = q) → Fintype.card Q ^ 3 ≤ K * v.length) :
    ∃ (x : Q → ℝ) (w : List α) (R : Finset Q), (∀ q, 0 ≤ x q) ∧
      (∃ p, 1 ≤ 6 * (K : ℝ) * x p) ∧ Fintype.card Q ≤ 24*K*R.card ∧
      ∀ q ∈ R, 1 ≤ (fiber M w q).card ∧ (fiber M w q).card ≤ 12*K ∧
        Balanced M K x w q := by
  have np : 0 < (Fintype.card Q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨M.start⟩ : 0 < Fintype.card Q)
  have kp : 0 < (K : ℝ) := by exact_mod_cast hk
  let a := 4 * (K : ℝ) / (Fintype.card Q : ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  have eq : a * (Fintype.card Q : ℝ)^2 = 4*K := div_mul_cancel₀ _ (by positivity)
  obtain ⟨Y, hy, hy', low⟩ := hard_input M hs K hk slow eq
  obtain ⟨x, W, prob, h, big⟩ := dual M ha (by positivity) Y hy hy' low
  have sz : (Fintype.card Q : ℝ) ≤ 6 * K * ∑ q, x q := by
    linarith only [(div_le_iff₀ (by positivity)).mp big]
  obtain ⟨w, _, R, count, good⟩ := balance M K hk ha eq h sz
  refine ⟨x, w, R, h.nonneg, ?_, count, good⟩
  obtain ⟨p, _, mx⟩ := exists_max_image univ x ⟨M.start, mem_univ _⟩
  have bound : ∑ q, x q ≤ (Fintype.card Q : ℝ) * x p := by
    simpa using sum_le_sum mx
  refine ⟨p, le_of_mul_le_mul_left ?_ np⟩
  linarith only [sz, mul_le_mul_of_nonneg_left bound kp.le]

/-- Compare tuples of r words of length at most T, reserving n letters upfront to move any single state. -/
def Window (K n r T : ℕ) : Prop :=
  4*K*(T+n) ≤ n^2 ∧ (12*K*r)^2 * balanceBound K * (T+n) < n^2

/-- Count how many indices i send a state to the i-th target state after reading the i-th word followed by w. -/
def visits {r : ℕ} (w : List α) (q : Fin r → Q) (u : Fin r → List α) (z : Q) : ℕ :=
  ∑ i, if M.evalFrom z (u i ++ w) = q i then 1 else 0

private theorem visits_sum {r : ℕ} (w : List α) (q : Fin r → Q) (u : Fin r → List α)
    (y : Q → ℝ) :
    ∑ z, (visits M w q u z : ℝ) * y z = ∑ i, push M w (push M (u i) y) (q i) := by
  simp only [← push_append]
  simp only [visits, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, sum_mul,
    ite_mul, one_mul, zero_mul, push, fiber, sum_filter]
  rw [sum_comm]

private theorem window_bound {K n r T t : ℕ} (h : Window K n r T) (ht : t ≤ T+n)
    {d : ℝ} (hd : d^2 * (n : ℝ)^2 ≤ (balanceBound K : ℝ) * t) :
    |12 * (K : ℝ) * r * d| < 1 := by
  have u : (12*K*r)^2 * balanceBound K * t < n^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) h.2
  have hu : (12 * (K : ℝ) * r)^2 * (balanceBound K : ℝ) * t < (n : ℝ)^2 := by
    exact_mod_cast u
  have e : (12 * (K : ℝ) * r * d)^2 * (n : ℝ)^2 < 1 * (n : ℝ)^2 := by
    rw [mul_pow, mul_assoc, one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) (by rwa [← mul_assoc])
  have b := lt_of_mul_lt_mul_right e (sq_nonneg _)
  rw [abs_lt]
  constructor <;> nlinarith

/-- A short prefix word sends weight at least 1/(6K) to any state z. -/
private theorem reach_mass (sc : ∀ p q, ∃ t, M.evalFrom p t = q)
    {K : ℕ} {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q) (heavy : ∃ p, 1 ≤ 6 * (K : ℝ) * x p)
    (z : Q) :
    ∃ t : List α, t.length < Fintype.card Q ∧ 1 ≤ 6 * (K : ℝ) * push M t x z := by
  obtain ⟨p, hp⟩ := heavy
  obtain ⟨u, h⟩ := sc p z
  obtain ⟨t, ht, hit⟩ := short_detect M {p} id (fun y => if y = z then 1 else 0)
    ⟨u, by simp [h]⟩
  have to_z : M.evalFrom p t = z := by simpa using hit
  have b := push_ge M t hx p
  rw [to_z] at b
  exact ⟨t, ht, hp.trans (mul_le_mul_of_nonneg_left b (by positivity))⟩

private theorem diff_lt {K r T : ℕ} (window : Window K (Fintype.card Q) r T)
    {x : Q → ℝ} {w : List α} {q : Q} (h : Balanced M K x w q)
    {t u v : List α} (ht : t.length < Fintype.card Q) (hu : u.length ≤ T) (hv : v.length ≤ T) :
    6 * (K : ℝ) * r *
      (push M w (push M v (push M t x)) q - push M w (push M u (push M t x)) q) < 1 := by
  have ctl (s : List α) (hs : s.length ≤ T) :
      |12 * (K : ℝ) * r * (push M w (push M s (push M t x)) q - push M w x q)| < 1 := by
    have len : (t ++ s).length ≤ T + Fintype.card Q := by rw [List.length_append]; omega
    rw [← push_append M t s]
    exact window_bound window len (h _ ((Nat.mul_le_mul_left _ len).trans window.1))
  linarith only [(abs_lt.mp (ctl v hv)).2, (abs_lt.mp (ctl u hu)).1]

/-- Both tuples use the same target states, which may vary by index. -/
theorem visits_eq (sc : ∀ p q, ∃ t, M.evalFrom p t = q)
    {K r T : ℕ} {x : Q → ℝ} {w : List α} {q : Fin r → Q}
    (hx : ∀ q, 0 ≤ x q) (heavy : ∃ p, 1 ≤ 6 * (K : ℝ) * x p)
    (balanced : ∀ i, Balanced M K x w (q i))
    (window : Window K (Fintype.card Q) r T) {u v : Fin r → List α}
    (hu : ∀ i, (u i).length ≤ T) (hv : ∀ i, (v i).length ≤ T)
    (inc : ∀ z, visits M w q u z ≤ visits M w q v z) :
    visits M w q u = visits M w q v := by
  funext z
  by_contra ne
  have more : visits M w q u z + 1 ≤ visits M w q v z := lt_of_le_of_ne (inc z) ne
  have rp : 0 < r := by
    by_contra! zero
    have := Nat.eq_zero_of_le_zero zero
    subst r
    simp [visits] at more
  obtain ⟨t, ht, mass⟩ := reach_mass M sc hx heavy z
  let y := push M t x
  let diff (p : Q) := (visits M w q v p : ℝ) * y p - (visits M w q u p : ℝ) * y p
  have low : y z ≤ ∑ p, diff p := by
    have hmore : (visits M w q u z : ℝ) + 1 ≤ visits M w q v z := by exact_mod_cast more
    have nn (p : Q) (_ : p ∈ univ) : 0 ≤ diff p :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast inc p) (push_nonneg M t hx p))
    refine le_trans ?_ (single_le_sum nn (mem_univ z))
    unfold diff
    linarith only [mul_le_mul_of_nonneg_right hmore (show 0 ≤ y z from push_nonneg M t hx z)]
  have point (i : Fin r) (_ : i ∈ univ) :
      6 * (K : ℝ) * r * (push M w (push M (v i) y) (q i) - push M w (push M (u i) y) (q i)) < 1 :=
    diff_lt M window (balanced i) ht (hu i) (hv i)
  have upper := sum_lt_sum_of_nonempty (s := univ) ⟨⟨0, rp⟩, mem_univ _⟩ point
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at upper
  unfold diff at low
  rw [sum_sub_distrib, visits_sum, visits_sum] at low
  change 1 ≤ 6 * (K : ℝ) * y z at mass
  linarith only [upper, mul_le_mul_of_nonneg_left low (show 0 ≤ 6 * (K : ℝ) * r by positivity),
    mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) r)]

/-- Choose a single word w and a large set of states R simultaneously; the tuple size r and length bound T can be chosen afterward. -/
theorem slow_visits (hs : Sync M) (sc : ∀ p q, ∃ t, M.evalFrom p t = q) (K : ℕ) (hk : 1 ≤ K)
    (slow : ∀ v : List α, (∃ q, ∀ p, M.evalFrom p v = q) → Fintype.card Q ^ 3 ≤ K * v.length) :
    ∃ (w : List α) (R : Finset Q), Fintype.card Q ≤ 24*K*R.card ∧
      (∀ q ∈ R, 1 ≤ (fiber M w q).card ∧ (fiber M w q).card ≤ 12*K) ∧
      ∀ (r T : ℕ), Window K (Fintype.card Q) r T →
        ∀ (q : Fin r → Q), (∀ i, q i ∈ R) → ∀ (u v : Fin r → List α),
        (∀ i, (u i).length ≤ T) → (∀ i, (v i).length ≤ T) →
        (∀ z, visits M w q u z ≤ visits M w q v z) → visits M w q u = visits M w q v := by
  obtain ⟨x, w, R, hx, heavy, enough, good⟩ := slow_balance M hs K hk slow
  refine ⟨w, R, enough, fun q hq => ⟨(good q hq).1, (good q hq).2.1⟩, ?_⟩
  intro r T window q hq u v hu hv inc
  exact visits_eq M sc hx heavy (fun i => (good _ (hq i)).2.2) window hu hv inc

/-- Pulling back the specified preimage by words of length at most T forms an antichain. -/
def AntichainAt (T : ℕ) (w : List α) (q : Q) : Prop :=
  ∀ (u v : List α), u.length ≤ T → v.length ≤ T →
    fiber M (u ++ w) q ⊆ fiber M (v ++ w) q → fiber M (u ++ w) q = fiber M (v ++ w) q

/-- State the conclusion for r = 1 purely in terms of set inclusion. -/
theorem slow_sperner (hs : Sync M) (sc : ∀ p q, ∃ t, M.evalFrom p t = q) (K : ℕ) (hk : 1 ≤ K)
    (slow : ∀ v : List α, (∃ q, ∀ p, M.evalFrom p v = q) → Fintype.card Q ^ 3 ≤ K * v.length) :
    ∃ (w : List α) (R : Finset Q), Fintype.card Q ≤ 24*K*R.card ∧
      ∀ q ∈ R, 1 ≤ (fiber M w q).card ∧ (fiber M w q).card ≤ 12*K ∧
        ∀ T, Window K (Fintype.card Q) 1 T → AntichainAt M T w q := by
  obtain ⟨w, R, enough, size, h⟩ := slow_visits M hs sc K hk slow
  refine ⟨w, R, enough, ?_⟩
  intro q hq
  refine ⟨(size q hq).1, (size q hq).2, ?_⟩
  intro T window u v hu hv inc
  specialize h 1 T window (fun _ => q) (fun _ => hq) (fun _ => u) (fun _ => v)
    (fun _ => hu) (fun _ => hv)
  simp only [visits, Fin.sum_univ_one, funext_iff] at h
  have rev := h fun z => by
    by_cases hz : M.evalFrom z (u ++ w) = q
    · simp [hz, (mem_fiber M).mp (inc ((mem_fiber M).mpr hz))]
    · simp [hz]
  refine Subset.antisymm inc fun z hz => (mem_fiber M).mpr ?_
  simpa [(mem_fiber M).mp hz] using rev z

end

end CernyProfile
