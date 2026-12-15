module

public import Cerny.Expansion
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Averaging images of short words

List images of a set S with multiplicity. Represent k-tuples of points in the complement
of each image by their indicator functions and consider the sum of squares of their average.
If the average k-th power of the mass of a neighborhood minus the image varies across points,
append the one-letter shift of the list to the original list. This strictly decreases the
sum of squares by a fixed amount, so the variation becomes small after finitely many steps.
-/

@[expose] public section

namespace CernyOscillation

open Finset CernyExpansion

/-- Arithmetic mean over a finite set. -/
def avg {I : Type*} [Fintype I] (f : I → ℚ) : ℚ := (∑ i, f i) / Fintype.card I

theorem avg_const (I : Type*) [Fintype I] [Nonempty I] (x : ℚ) :
    avg (fun _ : I => x) = x := by
  have h : (0 : ℚ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

section Averages

variable {I J : Type*} [Fintype I] [Fintype J]

theorem avg_mono {f g : I → ℚ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_upper [Nonempty I] {f : I → ℚ} {a : ℚ} (h : ∀ i, f i ≤ a) : avg f ≤ a :=
  (avg_mono (g := fun _ => a) h).trans_eq (avg_const I a)

theorem avg_add (f g : I → ℚ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]
  rfl

theorem avg_le_add [Nonempty I] {f g : I → ℚ} {a : ℚ} (h : ∀ i, f i ≤ g i + a) :
    avg f ≤ avg g + a := by
  have bound := avg_mono (g := fun i => g i + a) h
  rwa [avg_add g (fun _ => a), avg_const] at bound

theorem avg_mul_left (a : ℚ) (f : I → ℚ) :
    avg (fun i => a * f i) = a * avg f := by
  rw [avg, ← mul_sum, mul_div_assoc]
  rfl

theorem avg_mul_right (a : ℚ) (f : I → ℚ) :
    avg (fun i => f i * a) = avg f * a := by
  rw [avg, ← sum_mul, mul_div_right_comm]
  rfl

theorem avg_sum (f : I → J → ℚ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_join {n : ℕ} {W : Type*} (A B : Fin n → W) (f : W → ℚ) :
    avg (fun i => f (Fin.append A B i)) =
      (avg (fun i => f (A i)) + avg (fun i => f (B i)))/2 := by
  unfold avg
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fintype.card_fin, Nat.cast_add]
  rw [← add_div, ← div_mul_eq_div_div]
  ring

def dot (ρ : ℚ) (f g : J → ℚ) := ρ * ∑ x, f x * g x

theorem dot_avg_left (ρ : ℚ) (f : I → J → ℚ) (g : J → ℚ) :
    dot ρ (fun x => avg (fun i => f i x)) g = avg (fun i => dot ρ (f i) g) := by
  unfold dot
  rw [avg_mul_left, avg_sum]
  simp_rw [avg_mul_right]

theorem dot_avg_right (ρ : ℚ) (f : J → ℚ) (g : I → J → ℚ) :
    dot ρ f (fun x => avg (fun i => g i x)) = avg (fun i => dot ρ f (g i)) := by
  unfold dot
  rw [avg_mul_left, avg_sum]
  simp_rw [avg_mul_left]

/-- A gap in inner products with C reduces the squared norm of the average of two functions. -/
theorem midpoint {ρ η : ℚ} (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (A B C : J → ℚ) (unit : dot ρ C C ≤ 1)
    (gap : dot ρ C A + η/2 ≤ dot ρ C B) :
    let P := fun x => (A x + B x)/2
    dot ρ P P + η^2/16 ≤ (dot ρ A A + dot ρ B B)/2 := by
  let P := fun x => (A x + B x)/2
  have point (x : J) :
      P x * P x + η/4 * (C x * B x - C x * A x) ≤
      (A x * A x + B x * B x)/2 + η^2/16 * (C x * C x) := by
    unfold P
    linarith only [sq_nonneg (A x - B x + η/2 * C x)]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => point x) hρ
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div,
    sum_add_distrib, ← mul_sum] at h
  change dot ρ P P + η^2/16 ≤ _
  unfold dot at *
  linarith only [h, mul_le_mul_of_nonneg_left gap hη,
    mul_le_mul_of_nonneg_left unit (sq_nonneg η)]

end Averages

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {M : DFA α V} {G : V → Finset V} {r p e η : ℚ} {k T : ℕ}

/-- Indicator function of k-tuples with all coordinates in A. -/
def box (A : Finset V) (t : Fin k → V) : ℚ :=
  if t ∈ Fintype.piFinset (fun _ : Fin k => A) then 1 else 0

theorem dot_box (r : ℚ) (k : ℕ) (A B : Finset V) :
    dot (r^k) (box (k := k) A) (box B) = mass r (A ∩ B)^k := by
  have eq (t : Fin k → V) : box A t * box B t = box (A ∩ B) t := by
    simp only [box, Fintype.mem_piFinset, mem_inter, forall_and]
    by_cases a : ∀ i, t i ∈ A <;> simp [a]
  simp only [dot, eq]
  simp only [box, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    mul_one, Fintype.card_piFinset_const, Nat.cast_pow, mass, mul_pow]

def mix (A : I → Finset V) (t : Fin k → V) := avg fun i => box (A i)ᶜ t

def energy (r : ℚ) (k : ℕ) (A : I → Finset V) :=
  dot (r^k) (mix (k := k) A) (mix A)

theorem read_box (r : ℚ) (k : ℕ) (A : I → Finset V) (B : Finset V) :
    dot (r^k) (box (k := k) B) (mix A) = avg (fun i => mass r (B \ A i)^k) := by
  have eq (i : I) : B ∩ (A i)ᶜ = B \ A i := by ext; simp
  unfold mix
  rw [dot_avg_right]
  simp_rw [dot_box, eq]

theorem energy_eq (r : ℚ) (k : ℕ) (A : I → Finset V) :
    energy r k A = avg (fun i => avg fun j => mass r (A i ∪ A j)ᶜ ^ k) := by
  unfold energy mix
  rw [dot_avg_left]
  simp_rw [dot_avg_right, dot_box, compl_union]

theorem energy_nonneg (hr : 0 < r) (k : ℕ) (A : I → Finset V) :
    0 ≤ energy r k A :=
  mul_nonneg (pow_nonneg hr.le _) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem energy_upper [Nonempty I] (hr : 0 < r)
    (total : mass r (univ : Finset V) ≤ 1) (k : ℕ) (A : I → Finset V) :
    energy r k A ≤ 1 := by
  rw [energy_eq]
  exact avg_upper fun _ => avg_upper fun _ =>
    pow_le_one₀ (mass_nonneg hr.le _) ((mass_mono hr.le (subset_univ _)).trans total)

/-- On the unit interval, the increase in the k-th power is at most k times the original increase. -/
theorem pow_shift {a b δ : ℚ} (k : ℕ) (ha : 0 ≤ a) (ua : a ≤ 1)
    (hb : 0 ≤ b) (ub : b ≤ 1) (hδ : 0 ≤ δ) (gap : a ≤ b + δ) :
    a^k ≤ b^k + k*δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih ha
    have h' := mul_le_mul_of_nonneg_left gap (pow_nonneg hb k)
    have low := mul_le_mul_of_nonneg_left ua (mul_nonneg (Nat.cast_nonneg (α := ℚ) k) hδ)
    have up := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) hb ub) hδ
    linarith only [h, h', low, up]

omit [DecidableEq V] in
private theorem mass_pow_shift (hr : 0 < r) (total : mass r (univ : Finset V) ≤ 1)
    {δ : ℚ} (k : ℕ) {A B : Finset V} (hδ : 0 ≤ δ) (gap : mass r A ≤ mass r B + δ) :
    mass r A ^ k ≤ mass r B ^ k + k*δ :=
  pow_shift k (mass_nonneg hr.le _) ((mass_mono hr.le (subset_univ _)).trans total)
    (mass_nonneg hr.le _) ((mass_mono hr.le (subset_univ _)).trans total) hδ gap

private theorem compl_mass (r : ℚ) (A : Finset V) :
    mass r Aᶜ + mass r A = mass r (univ : Finset V) := by
  unfold mass
  rw [← mul_add, ← Nat.cast_add, add_comm _ A.card, card_add_card_compl, card_univ]

/-- Bound the increase in the squared norm of the average using the mass loss on unions of two images. -/
theorem energy_image [Nonempty I] (hr : 0 < r) (total : mass r (univ : Finset V) ≤ 1)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (k : ℕ) (A : I → Finset V) :
    energy r k (fun i => (A i).image f) ≤ energy r k A + k*e := by
  rw [energy_eq, energy_eq]
  apply avg_le_add
  intro i
  apply avg_le_add
  intro j
  apply mass_pow_shift hr total k he
  rw [← image_union]
  linarith only [pr.loss (A i ∪ A j), compl_mass r (A i ∪ A j),
    compl_mass r ((A i ∪ A j).image f)]

/-- Mapping x to y decreases the mass of the neighborhood outside each image by at most 2e. -/
private theorem test_image [Nonempty I] (hr : 0 < r) (total : mass r (univ : Finset V) ≤ 1)
    (deg : ∀ x, p ≤ mass r (G x) ∧ mass r (G x) ≤ p+e)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (k : ℕ) (A : I → Finset V) (x : V) :
    avg (fun i => mass r (G x \ A i)^k) ≤
      avg (fun i => mass r (G (f x) \ (A i).image f)^k) + k*(2*e) := by
  apply avg_le_add
  intro i
  apply mass_pow_shift hr total k (by positivity)
  linarith only [pr.row x (A i), (deg x).2, (deg (f x)).1,
    mass_diff r (G x) (A i), mass_diff r (G (f x)) ((A i).image f)]

/-- If the averages differ by more than η, concatenating the original list with its
one-letter shift reduces the sum of squares by at least η²/20. -/
private theorem descend {n : ℕ} [Nonempty (Fin n)] (hr : 0 < r)
    (total : mass r (univ : Finset V) ≤ 1)
    (deg : ∀ x, p ≤ mass r (G x) ∧ mass r (G x) ≤ p+e)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (hη : 0 < η) (hη' : η ≤ 1)
    (small : 100*(k:ℚ)*e ≤ η^2) (A : Fin n → Finset V) (x : V)
    (gap : avg (fun i => mass r (G (f x) \ A i)^k) + η <
      avg (fun i => mass r (G x \ A i)^k)) :
    energy r k (Fin.append A (fun i => (A i).image f)) + η^2/20 ≤ energy r k A := by
  let B := fun i => (A i).image f
  have lower : dot (r^k) (box (k := k) (G (f x))) (mix A) + η/2 ≤
      dot (r^k) (box (k := k) (G (f x))) (mix B) := by
    rw [read_box, read_box]
    unfold B
    linarith only [gap, test_image hr total deg pr he k A x, small,
      mul_le_mul_of_nonneg_left hη' hη.le, hη]
  have unit : dot (r^k) (box (k := k) (G (f x))) (box (G (f x))) ≤ 1 := by
    rw [dot_box]
    exact pow_le_one₀ (mass_nonneg hr.le _) ((mass_mono hr.le (subset_univ _)).trans total)
  have mid := midpoint (pow_nonneg hr.le k) hη.le _ _ _ unit lower
  have joined : mix (k := k) (Fin.append A B) =
      fun t => (mix A t + mix B t)/2 := by
    funext t
    exact avg_join A B (fun C => box Cᶜ t)
  change energy r k (Fin.append A B) + η^2/20 ≤ energy r k A
  have drop : energy r k (Fin.append A B) + η^2/16 ≤
      (energy r k A + energy r k B)/2 := by
    unfold energy
    rw [joined]
    exact mid
  have inc : energy r k B ≤ energy r k A + k*e := energy_image hr total pr he k A
  linarith only [drop, inc, small, sq_nonneg η]

def family (M : DFA α V) (S : Finset V) (w : I → List α) (i : I) :=
  S.image fun q => M.evalFrom q (w i)

omit [Fintype V] in
theorem family_join {n : ℕ} (M : DFA α V) (S : Finset V) (w : Fin n → List α)
    (z : α) :
    family M S (Fin.append w (fun i => w i ++ [z])) =
      Fin.append (family M S w) (fun i => (family M S w i).image (fun x => M.step x z)) := by
  funext i
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i
  · intro j
    simp only [family, Fin.append_left]
  · intro j
    simp only [family, Fin.append_right, DFA.evalFrom_append_singleton, image_image,
      Function.comp_def]

theorem energy_drift {n : ℕ} [Nonempty (Fin n)] (hr : 0 < r)
    (total : mass r (univ : Finset V) ≤ 1)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (A : Fin n → Finset V) (k : ℕ) :
    energy r k (Fin.append A (fun i => (A i).image f)) ≤ energy r k A + k*e := by
  let B := fun i => (A i).image f
  have mid := midpoint (pow_nonneg hr.le k) (le_refl (0:ℚ))
    (mix (k := k) A) (mix B) (fun _ => 0) (by simp [dot]) (by simp [dot])
  have joined : mix (k := k) (Fin.append A B) =
      fun t => (mix A t + mix B t)/2 := by
    funext t
    exact avg_join A B (fun C => box Cᶜ t)
  have inc : energy r k B ≤ energy r k A + k*e := energy_image hr total pr he k A
  change energy r k (Fin.append A B) ≤ _
  unfold energy at inc ⊢
  rw [joined]
  linarith only [mid,inc,mul_nonneg (Nat.cast_nonneg (α := ℚ) k) he]

private theorem joint {n : ℕ} [Nonempty (Fin n)] (hr : 0 < r)
    (total : mass r (univ : Finset V) ≤ 1)
    (deg : ∀ x, p ≤ mass r (G x) ∧ mass r (G x) ≤ p+e)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (hη : 0 < η) (hη' : η ≤ 1)
    {L : Finset ℕ} (small : 100*(∑ k ∈ L, (k:ℚ))*e ≤ η^2)
    (A : Fin n → Finset V) (hk : k ∈ L) (x : V)
    (gap : avg (fun i => mass r (G (f x) \ A i)^k) + η <
      avg (fun i => mass r (G x \ A i)^k)) :
    (∑ j ∈ L, energy r j (Fin.append A (fun i => (A i).image f))) + η^2/32 ≤
      ∑ j ∈ L, energy r j A := by
  let B := Fin.append A (fun i => (A i).image f)
  have h := single_le_sum (f := fun i : ℕ => (i:ℚ)) (fun _ _ => Nat.cast_nonneg _) hk
  have bound : 100*(k:ℚ)*e ≤ η^2 := by
    linarith only [small,mul_le_mul_of_nonneg_right h he]
  have drop : energy r k B + η^2/20 ≤ energy r k A :=
    descend hr total deg pr he hη hη' bound A x gap
  have u := sum_le_sum (s := L.erase k) fun j _ => energy_drift hr total pr he A j
  change (∑ j ∈ L.erase k, energy r j B) ≤ _ at u
  rw [sum_add_distrib,← sum_mul] at u
  have l : (∑ j ∈ L.erase k, (j:ℚ)) ≤ ∑ j ∈ L, (j:ℚ) := by
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  change (∑ j ∈ L, energy r j B) + _ ≤ _
  rw [← add_sum_erase _ _ hk,← add_sum_erase L (fun j => energy r j A) hk]
  linarith only [drop,small,u,mul_le_mul_of_nonneg_right l he,sq_nonneg η]

/-- Simultaneously bound the oscillation of power averages for finitely many exponents. -/
theorem moments (L : Finset ℕ) (hr : 0 < r) (total : mass r (univ : Finset V) ≤ 1)
    (deg : ∀ x, p ≤ mass r (G x) ∧ mass r (G x) ≤ p+e)
    (one : ∀ x y, ∃ z, M.step x z = y)
    (approx : ∀ z, Nearly G r e (fun x => M.step x z))
    (he : 0 ≤ e) (hη : 0 < η) (hη' : η ≤ 1)
    (small : 100*(∑ k ∈ L, (k:ℚ))*e ≤ η^2) (hT : 32*(L.card:ℚ) < (T:ℚ)*η^2) (S : Finset V) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ T) ∧
      ∀ k ∈ L, ∀ x y, avg (fun i => mass r (G x \ S.image (fun q => M.evalFrom q (w i))) ^ k) ≤
        avg (fun i => mass r (G y \ S.image (fun q => M.evalFrom q (w i))) ^ k) + η := by
  by_contra! fail
  have build (t : ℕ) (ht : t ≤ T) :
      ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ t) ∧
        (∑ k ∈ L, energy r k (family M S w)) + t*η^2/32 ≤ (L.card:ℚ) := by
    induction t with
    | zero =>
      refine ⟨1, by decide, fun _ => [], fun _ => le_rfl, ?_⟩
      simpa using sum_le_sum (s := L) fun k _ => energy_upper hr total k (family M S (fun _ : Fin 1 => []))
    | succ t ih =>
      obtain ⟨n, hn, w, len, old⟩ := ih (by omega)
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨k, hk, x, y, gap⟩ := fail n hn w (fun i => (len i).trans (by omega))
      obtain ⟨z, rfl⟩ := one x y
      have drop := joint hr total deg (approx z) he hη hη' small (family M S w) hk x gap
      refine ⟨n+n, by omega, Fin.append w (fun i => w i ++ [z]), ?_, ?_⟩
      · intro i
        refine Fin.addCases (m := n) (n := n) ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact (len j).trans (Nat.le_succ _)
        · intro j
          rw [Fin.append_right, List.length_append, List.length_singleton]
          exact Nat.add_le_add_right (len j) 1
      · rw [family_join, Nat.cast_succ]
        linarith only [old, drop]
  obtain ⟨_, _, w, _, bound⟩ := build T le_rfl
  linarith only [bound, hT, sum_nonneg (s := L) fun k _ => energy_nonneg hr k (family M S w)]

/-- There exists a list of short words for which the average k-th power of the mass
of a neighborhood minus the image agrees within η at all points. -/
theorem smooth (hr : 0 < r) (total : mass r (univ : Finset V) ≤ 1)
    (deg : ∀ x, p ≤ mass r (G x) ∧ mass r (G x) ≤ p+e)
    (one : ∀ x y, ∃ z, M.step x z = y)
    (approx : ∀ z, Nearly G r e (fun x => M.step x z))
    (he : 0 ≤ e) (_hk : 0 < k) (hη : 0 < η) (hη' : η ≤ 1)
    (small : 100*(k:ℚ)*e ≤ η^2) (hT : 32 < (T:ℚ)*η^2) (S : Finset V) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ T) ∧
      ∀ x y, avg (fun i => mass r (G x \ S.image (fun q => M.evalFrom q (w i))) ^ k) ≤
        avg (fun i => mass r (G y \ S.image (fun q => M.evalFrom q (w i))) ^ k) + η := by
  obtain ⟨n,hn,w,l,h⟩ := moments (M := M) (T := T) {k} hr total deg one approx he hη hη'
    (by simpa using small) (by simpa using hT) S
  exact ⟨n,hn,w,l,h k (mem_singleton_self _)⟩

end CernyOscillation
