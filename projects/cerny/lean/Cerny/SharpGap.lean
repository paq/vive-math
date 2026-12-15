module

public import Cerny.Ranks
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Binary automaton realizing equality for the compression gap

Arrange the states in a line from 0 to n−1. Letter A shifts right by one and returns to n−k−1 at the right end;
letter B shifts left by one and returns to k−1 at the left end. Until the global image first drops to size k,
it remains an integer interval; at that moment it equals [0,k−1], and thereafter its diameter is at most k.
-/

@[expose] public section

namespace CernySharpGap

open Finset CernyRanks

variable {n k l r : ℕ}

/-- false represents A and true represents B. -/
def M (hk : 2 ≤ k) (hn : k < n) : DFA Bool (Fin n) where
  step x a := if a then
      ⟨if x.val = 0 then k-1 else x.val-1, by split <;> omega⟩
    else
      ⟨if x.val+1 < n then x.val+1 else n-k-1, by split <;> omega⟩
  start := ⟨0, lt_trans (lt_of_lt_of_le (by decide) hk) hn⟩
  accept := ∅

variable (hk : 2 ≤ k) (hn : k < n)

theorem step_A (x : Fin n) :
    ((M hk hn).step x false).val = if x.val+1 < n then x.val+1 else n-k-1 := rfl

theorem step_B (x : Fin n) :
    ((M hk hn).step x true).val = if x.val = 0 then k-1 else x.val-1 := rfl

theorem eval_A (x : Fin n) (j : ℕ) (h : x.val + j < n) :
    ((M hk hn).evalFrom x (List.replicate j false)).val = x.val + j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih] <;> rw [step_A] <;> split <;> omega

theorem eval_B (x : Fin n) (j : ℕ) (h : j ≤ x.val) :
    ((M hk hn).evalFrom x (List.replicate j true)).val = x.val - j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih] <;> rw [step_B] <;> split <;> omega

theorem stronglyConnected (x y : Fin n) : ∃ w, (M hk hn).evalFrom x w = y := by
  rcases le_total x.val y.val with h | h
  · refine ⟨List.replicate (y.val-x.val) false, Fin.ext ?_⟩
    rw [eval_A hk hn _ _ (by omega)]
    omega
  · refine ⟨List.replicate (x.val-y.val) true, Fin.ext ?_⟩
    rw [eval_B hk hn _ _ (by omega)]
    omega

/-- Each letter is injective away from a single endpoint. -/
theorem card_drop_le_one (S : Finset (Fin n)) (a : Bool) :
    S.card ≤ (run (M hk hn) S [a]).card + 1 := by
  let e : Fin n := if a then ⟨0, by omega⟩ else ⟨n-1, by omega⟩
  have inj : Set.InjOn (fun x => (M hk hn).step x a) ↑(S.erase e) := by
    intro x hx y hy he
    have hx' : x.val ≠ e.val := fun h => (mem_erase.mp hx).1 (Fin.ext h)
    have hy' : y.val ≠ e.val := fun h => (mem_erase.mp hy).1 (Fin.ext h)
    apply Fin.ext
    have eq := congrArg Fin.val he
    cases a <;> simp only [e, Bool.false_eq_true, ite_false, ite_true,
      step_A, step_B] at hx' hy' eq <;> split_ifs at eq <;> omega
  have sub : (S.erase e).image (fun x => (M hk hn).step x a) ⊆ run (M hk hn) S [a] :=
    image_subset_image (erase_subset _ _)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have := pred_card_le_card_erase (s := S) (a := e)
  omega

/-- Closed integer interval. -/
def band (n l r : ℕ) : Finset (Fin n) := univ.filter fun x => l ≤ x.val ∧ x.val ≤ r

theorem mem_band {x : Fin n} : x ∈ band n l r ↔ l ≤ x.val ∧ x.val ≤ r := by simp [band]

theorem card_band (hr : r < n) : (band n l r).card = r + 1 - l := by
  have eq : (band n l r).image Fin.val = Icc l r := by
    ext i
    rw [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_band.mp hx
    · intro h
      exact ⟨⟨i, by omega⟩, mem_band.mpr h, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, eq, Nat.card_Icc]

theorem band_full (n : ℕ) : band n 0 (n-1) = univ := by
  ext x
  rw [mem_band]
  exact iff_of_true (by omega) (mem_univ _)

theorem run_band_A (h : l+k ≤ r) (hr : r < n) :
    run (M hk hn) (band n l r) [false] =
      band n (min (l+1) (n-k-1)) (min (r+1) (n-1)) := by
  ext y
  simp only [run, mem_image, DFA.evalFrom_singleton, mem_band, Fin.ext_iff, step_A]
  constructor
  · rintro ⟨x, hx, eq⟩
    split at eq <;> omega
  · intro hy
    by_cases hl : l < y.val
    · refine ⟨⟨y.val-1, by omega⟩, ?_⟩
      dsimp
      split <;> omega
    · refine ⟨⟨n-1, by omega⟩, ?_⟩
      dsimp
      split <;> omega

theorem run_band_B (h : l+k ≤ r) (hr : r < n) :
    run (M hk hn) (band n l r) [true] = band n (l-1) (r-1) := by
  ext y
  simp only [run, mem_image, DFA.evalFrom_singleton, mem_band, Fin.ext_iff, step_B]
  constructor
  · rintro ⟨x, hx, eq⟩
    split at eq <;> omega
  · intro hy
    refine ⟨⟨y.val+1, by omega⟩, ?_⟩
    dsimp
    omega

variable {S : Finset (Fin n)} {a : Bool}

/-- Predicate asserting that the set is an integer interval of at least k+1 states. -/
def Wide (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ l r, l+k ≤ r ∧ r < n ∧ S = band n l r

/-- Predicate asserting that every two states are at distance at most k. -/
def Narrow (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.val ≤ y.val + k

theorem Wide.card_gt (hs : Wide k S) : k < S.card := by
  obtain ⟨l, r, h, hr, rfl⟩ := hs
  rw [card_band hr]
  omega

theorem narrow_band (n k : ℕ) : Narrow k (band n 0 (k-1)) := by
  intro x hx y _
  have := (mem_band.mp hx).2
  omega

theorem wide_step (hs : Wide k S) (a : Bool) :
    Wide k (run (M hk hn) S [a]) ∨ run (M hk hn) S [a] = band n 0 (k-1) := by
  obtain ⟨l, r, h, hr, rfl⟩ := hs
  cases a
  · rw [run_band_A hk hn h hr]
    exact .inl ⟨_, _, by omega, by omega, rfl⟩
  · rw [run_band_B hk hn h hr]
    by_cases hw : l-1+k ≤ r-1
    · exact .inl ⟨_, _, hw, by omega, rfl⟩
    · right
      rw [show l-1 = 0 by omega, show r = k by omega]

theorem narrow_step (hs : Narrow k S) (a : Bool) : Narrow k (run (M hk hn) S [a]) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  have hpq := hs p hp q hq
  have hqp := hs q hq p hp
  cases a <;> simp only [DFA.evalFrom_singleton, step_A, step_B] <;> split_ifs <;> omega

theorem narrow_run (hs : Narrow k S) (w : List Bool) : Narrow k (run (M hk hn) S w) := by
  induction w generalizing S with
  | nil => simpa [run] using hs
  | cons a w ih =>
    rw [← List.singleton_append, run_append]
    exact ih (narrow_step hk hn hs a)

/-- Once the diameter is at most k, the only merge that can occur is between 0 and k under B. -/
theorem drop_iff (hs : Narrow k S) (a : Bool) :
    (run (M hk hn) S [a]).card < S.card ↔
      a = true ∧ (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨k, hn⟩ : Fin n) ∈ S := by
  constructor
  · intro hd
    by_contra h
    apply hd.ne
    apply card_image_of_injOn
    intro x hx y hy he
    have hxy := hs x hx y hy
    have hyx := hs y hy x hx
    have eq := congrArg Fin.val he
    simp only [DFA.evalFrom_singleton] at eq
    cases a
    · rw [step_A, step_A] at eq
      apply Fin.ext
      split_ifs at eq <;> omega
    · rw [step_B, step_B] at eq
      by_cases hne : x = y
      · exact hne
      exfalso
      apply h
      refine ⟨rfl, ?_⟩
      by_cases hz : x.val = 0
      · have ex : x = ⟨0, by omega⟩ := Fin.ext hz
        have ey : y = ⟨k, hn⟩ := Fin.ext (show y.val = k by split_ifs at eq <;> omega)
        exact ⟨ex ▸ hx, ey ▸ hy⟩
      · have ey : y = ⟨0, by omega⟩ := Fin.ext (show y.val = 0 by split_ifs at eq <;> omega)
        have ex : x = ⟨k, hn⟩ := Fin.ext (show x.val = k by split_ifs at eq <;> omega)
        exact ⟨ey ▸ hy, ex ▸ hx⟩
  · rintro ⟨rfl, hx, hy⟩
    refine lt_of_le_of_ne (run_le _ _ _) fun he => ?_
    have eq := card_image_iff.mp he hx hy (by
      apply Fin.ext
      simp only [DFA.evalFrom_singleton, step_B]
      split_ifs <;> omega)
    have : 0 = k := congrArg Fin.val eq
    omega

theorem drop_subset (hs : Narrow k S) (hd : (run (M hk hn) S [a]).card < S.card) :
    run (M hk hn) S [a] ⊆ band n 0 (k-1) := by
  obtain ⟨rfl, h0, _⟩ := (drop_iff hk hn hs a).mp hd
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have : x.val ≤ 0 + k := hs x hx _ h0
  rw [mem_band, DFA.evalFrom_singleton, step_B]
  split <;> omega

/-- The global image is either an interval of at least k+1 states or a set of at most k states of diameter at most k. -/
theorem reachable (w : List Bool) :
    Wide k (states (M hk hn) w) ∨
      Narrow k (states (M hk hn) w) ∧ (states (M hk hn) w).card ≤ k := by
  induction w using List.reverseRecOn with
  | nil =>
    left
    refine ⟨0, n-1, by omega, by omega, ?_⟩
    simp [states, run, band_full]
  | append_singleton w a ih =>
    have eq : states (M hk hn) (w ++ [a]) = run (M hk hn) (states (M hk hn) w) [a] :=
      run_append _ _ _ _
    rw [eq]
    rcases ih with hw | ⟨hs, hc⟩
    · rcases wide_step hk hn hw a with ha | ha
      · exact .inl ha
      · rw [ha]
        exact .inr ⟨narrow_band _ _, by rw [card_band (by omega)]; omega⟩
    · exact .inr ⟨narrow_step hk hn hs a, (run_le _ _ _).trans hc⟩

/-- At the first moment the image shrinks to at most k states, it equals [0,k−1]. -/
theorem first_drop {w : List Bool} (hw : k < (states (M hk hn) w).card)
    (hd : (run (M hk hn) (states (M hk hn) w) [a]).card ≤ k) :
    run (M hk hn) (states (M hk hn) w) [a] = band n 0 (k-1) := by
  have hs := (reachable hk hn w).resolve_right (fun h => hw.not_ge h.2)
  exact (wide_step hk hn hs a).resolve_left (fun h => h.card_gt.not_ge hd)

end CernySharpGap
