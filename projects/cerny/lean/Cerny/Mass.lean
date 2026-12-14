module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin

/-!
# Weighted preimages and unit transfers

For any self-map on a finite set, measure the change in weight under preimages via the inflow into each point.
Truncating the weights at height k does not increase the deficit at any point.
-/

@[expose] public section

namespace CernyMass
open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def fiber (f : Q → Q) (y : Q) := univ.filter fun x => f x = y

def incoming (p : Q → ℕ) (f : Q → Q) (y : Q) := ∑ x ∈ fiber f y, p x

def cap (k : ℕ) (p : Q → ℕ) (x : Q) := min k (p x)

def deficit (p : Q → ℕ) (f : Q → Q) := ∑ y, (p y - incoming p f y)

def Move (p : Q → ℕ) (f : Q → Q) (s r : Q) : Prop :=
  ∀ y, incoming p f y + (if y = r then 1 else 0) = p y + (if y = s then 1 else 0)

variable {p : Q → ℕ} {f : Q → Q} {x y s r : Q}

@[simp] theorem mem_fiber : x ∈ fiber f y ↔ f x = y := by simp [fiber]

theorem total (p : Q → ℕ) (f : Q → Q) : ∑ y, incoming p f y = ∑ x, p x :=
  sum_fiberwise univ f p

theorem deficit_eq_surplus (p : Q → ℕ) (f : Q → Q) :
    deficit p f = ∑ y, (incoming p f y - p y) := by
  have e (y : Q) : (p y - incoming p f y) + incoming p f y =
      (incoming p f y - p y) + p y := by omega
  have h := sum_congr (s₁ := univ) rfl (fun y _ => e y)
  rw [sum_add_distrib, sum_add_distrib, total] at h
  exact Nat.add_right_cancel h

theorem incoming_cap_le (p : Q → ℕ) (f : Q → Q) (k : ℕ) (y : Q) :
    min k (incoming p f y) ≤ incoming (cap k p) f y := by
  unfold incoming cap
  induction fiber f y using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    omega

theorem deficit_cap_pointwise (p : Q → ℕ) (f : Q → Q) (k : ℕ) (y : Q) :
    cap k p y - incoming (cap k p) f y ≤ p y - incoming p f y := by
  have h := incoming_cap_le p f k y
  unfold cap at *
  omega

theorem deficit_cap_le (p : Q → ℕ) (f : Q → Q) (k : ℕ) :
    deficit (cap k p) f ≤ deficit p f :=
  sum_le_sum fun y _ => deficit_cap_pointwise p f k y

theorem deficit_one_eq_missed (f : Q → Q) :
    deficit (fun _ => 1) f = (univ.filter fun y => ¬ ∃ x, f x = y).card := by
  unfold deficit
  have he : (univ.filter fun y => ¬ ∃ x, f x = y).card =
      ∑ y, if ¬ ∃ x, f x = y then 1 else 0 := by rw [← sum_filter]; simp
  rw [he]
  apply sum_congr rfl
  intro y _
  by_cases h : ∃ x, f x = y
  · obtain ⟨x, hx⟩ := h
    have hp := card_pos.mpr (show (fiber f y).Nonempty from ⟨x, mem_fiber.mpr hx⟩)
    simp [incoming, show ∃ x, f x = y from ⟨x, hx⟩, Nat.sub_eq_zero_of_le hp]
  · have he : fiber f y = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      h ⟨x, mem_fiber.mp hx⟩
    simp [incoming, he, h]

theorem missed_le_deficit (hp : ∀ x, 0 < p x) (f : Q → Q) :
    (univ.filter fun y => ¬ ∃ x, f x = y).card ≤ deficit p f := by
  have he : cap 1 p = fun _ => 1 := funext fun x => min_eq_left (hp x)
  rw [← deficit_one_eq_missed, ← he]
  exact deficit_cap_le p f 1

theorem Move.preimage (h : Move p f s r) (S : Finset Q) :
    (∑ x ∈ univ.filter (fun x => f x ∈ S), p x) + (if r ∈ S then 1 else 0) =
      (∑ x ∈ S, p x) + (if s ∈ S then 1 else 0) := by
  have e := sum_congr (s₁ := S) rfl (fun y _ => h y)
  simpa only [sum_add_distrib, incoming, fiber, sum_fiberwise_eq_sum_filter, sum_ite_eq'] using e

theorem Move.deficit_le (h : Move p f s r) : deficit p f ≤ 1 := by
  calc
    _ ≤ ∑ y : Q, (if y = r then 1 else 0) := by
      apply sum_le_sum
      intro y _
      have := h y
      omega
    _ = 1 := by simp

/-- If there is only one candidate point for deficit or surplus, equality follows from the total sum. -/
theorem move_of_le (h : ∀ y, p y + (if y = s then 1 else 0) ≤
    incoming p f y + (if y = r then 1 else 0)) : Move p f s r := by
  have he : (∑ y, (p y + (if y = s then 1 else 0))) =
      ∑ y, (incoming p f y + (if y = r then 1 else 0)) := by
    simp [sum_add_distrib, total]
  intro y
  by_contra hne
  exact (sum_lt_sum (fun z _ => h z)
    ⟨y, mem_univ y, lt_of_le_of_ne (h y) (Ne.symm hne)⟩).ne he

theorem Move.card_fibers (h : Move p f s r) (hp : ∀ z, 0 < p z)
    {a b : Q} (hab : a ≠ b) (he : f a = f b) :
    ∀ z, (fiber f z).card + (if z = r then 1 else 0) =
      1 + (if z = f a then 1 else 0) := by
  have hu : Move (fun _ => 1) f (f a) r := by
    apply move_of_le
    intro z
    simp [incoming]
    by_cases ht : z = f a
    · subst z
      have h₂ := (one_lt_card (s := fiber f (f a))).mpr
        ⟨a, mem_fiber.mpr rfl, b, mem_fiber.mpr he.symm, hab⟩
      simp only [ite_true]
      omega
    by_cases hr : z = r
    · simp only [ite_eq_left hr, ite_eq_right ht]; omega
    · have hn : (fiber f z).Nonempty := by
        by_contra hempty
        have hz := h z
        simp [hr, incoming, not_nonempty_iff_eq_empty.mp hempty] at hz
        have := hp z
        omega
      have := card_pos.mpr hn
      simp only [ht, ite_false]
      omega
  simpa [Move, incoming] using hu

theorem Move.spectrum (h : Move p f s r) (hsr : s ≠ r) (φ : ℕ → ℕ) :
    (∑ z, φ (incoming p f z)) + φ (p s) + φ (p r) =
      (∑ z, φ (p z)) + φ (p s + 1) + φ (p r - 1) := by
  have e (z : Q) : φ (incoming p f z) + (if z = s then φ (p s) else 0) +
        (if z = r then φ (p r) else 0) =
      φ (p z) + (if z = s then φ (p s + 1) else 0) +
        (if z = r then φ (p r - 1) else 0) := by
    have hz := h z
    by_cases hs : z = s
    · subst z
      simp [hsr] at hz ⊢
      rw [hz, Nat.add_comm]
    by_cases hr : z = r
    · subst z
      simp [hs] at hz ⊢
      rw [show p r - 1 = incoming p f r by omega, Nat.add_comm]
    simp [hs, hr] at hz ⊢
    rw [hz]
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using
    (sum_congr (s₁ := univ) rfl (fun z _ => e z))

theorem Move.perm (h : Move p f s r) (hsr : s ≠ r) (hi : Function.Injective f) :
    p r = p s + 1 := by
  let φ : ℕ → ℕ := fun i => if i = p s + 1 then 1 else 0
  have hφ (z : Q) : φ (incoming p f z) = incoming (φ ∘ p) f z := by
    obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.mp hi z
    have he : fiber f (f x) = {x} := by ext; simp [hi.eq_iff]
    simp [incoming, he, Function.comp]
  have he := h.spectrum hsr φ
  simp_rw [hφ] at he
  rw [total] at he
  by_contra hne
  simp [φ, hne] at he
  omega

/-- Two distinct points mapping to the same point must have weights 1 and p s. -/
theorem Move.merge (h : Move p f s r) (hp : ∀ z, 0 < p z)
    {a b : Q} (hab : a ≠ b) (he : f a = f b) :
    p r = 1 ∧ fiber f r = ∅ ∧ fiber f (f a) = {a,b} ∧
    ((p a = 1 ∧ p b = p s) ∨ (p b = 1 ∧ p a = p s)) := by
  have hc := h.card_fibers hp hab he
  have h₂ := (one_lt_card (s := fiber f (f a))).mpr
    ⟨a, mem_fiber.mpr rfl, b, mem_fiber.mpr he.symm, hab⟩
  have htr : f a ≠ r := by
    intro eq
    have ht := hc (f a)
    simp [eq] at ht h₂
    omega
  have hr : fiber f r = ∅ := card_eq_zero.mp (by simpa [Ne.symm htr] using hc r)
  have hab' : fiber f (f a) = {a,b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, he]
    · rw [card_pair hab]
      have ht := hc (f a)
      simp [htr] at ht
      omega
  have hr' := h r
  simp only [incoming, hr, sum_empty, ite_true, zero_add] at hr'
  have pr := hp r
  have hsr : s ≠ r := by intro eq; subst s; simp at hr'; omega
  have h1 : p r = 1 := by simp [Ne.symm hsr] at hr'; omega
  refine ⟨h1, hr, hab', ?_⟩
  have spec (φ : ℕ → ℕ) (hz : φ 0 = 0) :
      φ (p a + p b) + φ (p s) + φ 1 = φ (p s + 1) + φ (p a) + φ (p b) := by
    have e (z : Q) : incoming (φ ∘ p) f z + (if z = f a then φ (p a + p b) else 0) =
        φ (incoming p f z) + (if z = f a then φ (p a) + φ (p b) else 0) := by
      by_cases ht : z = f a
      · subst z
        simp [incoming, hab', hab, Nat.add_comm]
      by_cases hm : z = r
      · subst z
        simp [incoming, hr, ht, hz]
      obtain ⟨x, hx⟩ := (card_eq_one (s := fiber f z)).mp (by simpa [ht, hm] using hc z)
      simp [incoming, hx, ht]
    have hsum := sum_congr (s₁ := univ) rfl (fun z _ => e z)
    simp only [sum_add_distrib, total, sum_ite_eq', mem_univ, ite_true, Function.comp_apply] at hsum
    have hφ := h.spectrum hsr φ
    rw [h1, Nat.sub_self, hz] at hφ
    omega
  have ha := hp a
  have hb := hp b
  have hsum : p a + p b = p s + 1 := by
    have hφ := spec (fun i => if i = p a + p b then 1 else 0) (by simp [show 0 ≠ p a + p b by omega])
    split_ifs at hφ <;> omega
  have hφ := spec (fun i => if i = 1 then 1 else 0) rfl
  split_ifs at hφ <;> omega

/-- Retaining the part above height p s does not change the destination of the transferred unit. -/
theorem Move.cap_high (h : Move p f s r) {k : ℕ} (hk : p s < k) :
    Move (cap k p) f s r := by
  apply move_of_le
  intro z
  have hz := h z
  have hu := incoming_cap_le p f k z
  unfold cap at *
  by_cases e : z = s
  · subst z
    simp only [ite_true] at *
    omega
  simp only [e, ite_false] at *
  omega

/-- A permutation with the two swapped heights truncated to the same value preserves weight. -/
theorem Move.cap_perm (h : Move p f s r) (hi : Function.Injective f)
    {k : ℕ} (hk : k ≤ p s) : ∀ z, incoming (cap k p) f z = cap k p z := by
  have he : Move (cap k p) f r r := by
    apply move_of_le
    intro z
    have hu := incoming_cap_le p f k z
    have hz := h z
    unfold cap at *
    by_cases hsr : s = r
    · subst s
      omega
    have hr := h.perm hsr hi
    by_cases e : z = r
    · subst z
      simp [Ne.symm hsr] at hz
      omega
    simp only [e, ite_false] at hz
    omega
  intro z
  exact Nat.add_right_cancel (he z)

/-- For a letter with a merge, the destination at the lower level is the merge target f a. -/
theorem Move.cap_merge (h : Move p f s r) (hp : ∀ z, 0 < p z)
    {a b : Q} (hab : a ≠ b) (he : f a = f b) {k : ℕ} (hk : 0 < k) (hl : k ≤ p s) :
    Move (cap k p) f (f a) r := by
  obtain ⟨_, _, hf, hw⟩ := h.merge hp hab he
  apply move_of_le
  intro z
  by_cases ht : z = f a
  · subst z
    simp only [incoming, hf, sum_insert (notMem_singleton.mpr hab), sum_singleton, cap, ite_true]
    omega
  have hz := h z
  have hu := incoming_cap_le p f k z
  unfold cap at *
  simp only [ht, ite_false]
  omega

end CernyMass
