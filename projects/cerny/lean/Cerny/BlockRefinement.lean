module

public import Cerny.BlockTransport

/-!
# Upper bound using the number of blocks of size at least 2

When partitioning n points into m blocks, let C = n−m be the excess
and R be the number of blocks of size at least 2.
If each point's neighborhood contains at most d+e whole blocks, and each block
is completely adjacent to at least d other blocks, then the number of ordered edges is
at most C² + RC + 2(n−R)d + 2ne.
-/

@[expose] public section

namespace CernyBlockRefinement

open Finset CernyBlockCount CernyBlockTransport CernyTransport CernyReturn CernyThreshold

variable {Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
variable {π : Q → X} {G : Q → Finset Q} {Γ : X → Finset X} {d D F s t : ℕ}

/-- Count 1 only for blocks with positive excess. -/
def large (π : Q → X) (x : X) : ℕ := if excess π x = 0 then 0 else 1

omit [DecidableEq Q] [Fintype X] in
theorem large_le (π : Q → X) (x : X) : large π x ≤ excess π x := by
  unfold large
  split <;> omega

/-- Number of points in block x whose neighborhood contains all of block y. -/
def hits (π : Q → X) (G : Q → Finset Q) (x y : X) :=
  ∑ q ∈ block π x, flag (whole π G q) y

theorem sum_hits (π : Q → X) (G : Q → Finset Q) :
    ∑ x, ∑ y, hits π G x y = ∑ q, (whole π G q).card := by
  rw [← sum_block π (fun q => (whole π G q).card)]
  apply sum_congr rfl
  intro x _
  unfold hits
  rw [sum_comm]
  simp_rw [sum_flag]

private theorem hit_row (onto : Function.Surjective π) (G : Q → Finset Q) (x y : X) :
    between π G x y ≤ (excess π x + 1) * excess π y + hits π G x y := by
  have h (q : Q) : exceptions π G (fun _ => ∅) q = whole π G q := by
    ext
    simp
  simpa only [show flag (∅ : Finset X) y = 0 by simp [flag], add_zero, faults, h, hits] using
    between_row onto G (fun _ => ∅) x y

private theorem hit_full (onto : Function.Surjective π)
    (sub : ∀ q, Γ (π q) ⊆ whole π G q) {x y : X} (edge : y ∈ Γ x) :
    hits π G x y = excess π x + 1 := by
  have h (q : Q) (hq : q ∈ block π x) : flag (whole π G q) y = 1 := by
    have e := sub q (show y ∈ Γ (π q) by rwa [mem_block.mp hq])
    simp [flag, e]
  rw [hits, sum_const_nat h, mul_one, card_block onto]

/-- If x has positive excess, sum over row x; otherwise count backwards from y.
On edges of Γ, subtract the double-counting of whole blocks on both sides. -/
theorem pair_bound (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (gsym : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y) (sub : ∀ q, Γ (π q) ⊆ whole π G q) (x y : X) :
    between π G x y + large π x * flag (Γ x) y + large π y * flag (Γ y) x ≤
      (excess π x + large π x) * excess π y + hits π G x y + hits π G y x := by
  have f := hit_row onto G x y
  have b := hit_row onto G y x
  rw [between_symm symm π y x] at b
  have l := large_le π y
  by_cases h : y ∈ Γ x
  · have h' := (gsym x y).mp h
    rw [hit_full onto sub h] at f ⊢
    rw [hit_full onto sub h'] at b ⊢
    simp only [flag, h, h', ↓reduceIte, mul_one]
    by_cases a : excess π x = 0
    · simp only [a, large, ↓reduceIte, zero_add, zero_mul, mul_zero] at b ⊢
      split <;> omega
    · rw [large, ite_eq_right a]
      omega
  · have h' := mt (gsym x y).mpr h
    simp only [flag, h, h', ↓reduceIte, mul_zero, add_zero]
    by_cases a : excess π x = 0
    · simp only [a, large, ↓reduceIte, zero_add, zero_mul, mul_zero] at b ⊢
      omega
    · rw [large, ite_eq_right a]
      omega

/-- Let R be the number of large blocks; every vertex in Γ has degree at least d. -/
theorem total (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (gsym : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y) (sub : ∀ q, Γ (π q) ⊆ whole π G q)
    (low : ∀ x, d ≤ (Γ x).card) (high : ∀ q, (whole π G q).card ≤ d+F+D) :
    let C := Fintype.card Q - Fintype.card X
    let R := ∑ x, large π x
    (∑ q, (G q).card) + 2*R*d ≤ (C+R)*C + 2*Fintype.card Q*(d+F+D) := by
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => pair_bound onto symm gsym sub x y
  simp only [sum_add_distrib] at h
  have hw : ∑ x, ∑ y, large π y * flag (Γ y) x =
      ∑ y, ∑ x, large π y * flag (Γ y) x := sum_comm
  have hh : ∑ x, ∑ y, hits π G y x = ∑ y, ∑ x, hits π G y x := sum_comm
  rw [sum_between, hw, hh, sum_weight (large π), sum_hits] at h
  have B : ∑ x, ∑ y, (excess π x + large π x) * excess π y =
      (Fintype.card Q - Fintype.card X + ∑ x, large π x) *
        (Fintype.card Q - Fintype.card X) := by
    simp_rw [← mul_sum]
    rw [← sum_mul, sum_add_distrib, sum_excess onto]
  rw [B] at h
  have lo := sum_le_sum (s := univ) fun x _ => Nat.mul_le_mul_left (large π x) (low x)
  rw [← sum_mul] at lo
  have hi := sum_le_sum (s := univ) fun q _ => high q
  rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hi
  dsimp only
  linarith only [h, lo, hi]

/-- Take the larger of the values at the two endpoints of 0 ≤ R ≤ C. -/
def refined (n m d F D : ℕ) :=
  max (2*(n-m)^2 + 2*m*d) ((n-m)^2 + 2*n*d) + 2*n*(F+D)

theorem bound (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (gsym : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y) (sub : ∀ q, Γ (π q) ⊆ whole π G q)
    (low : ∀ x, d ≤ (Γ x).card) (high : ∀ q, (whole π G q).card ≤ d+F+D) :
    ∑ q, (G q).card ≤ refined (Fintype.card Q) (Fintype.card X) d F D := by
  let C := Fintype.card Q - Fintype.card X
  let R := ∑ x, large π x
  have h := total onto symm gsym sub low high
  dsimp only at h
  have hr : R ≤ C := (sum_le_sum (s := univ) fun x _ => large_le π x).trans_eq (sum_excess onto)
  have he : C + Fintype.card X = Fintype.card Q :=
    Nat.sub_add_cancel (Fintype.card_le_of_surjective _ onto)
  unfold refined
  rcases le_total (2*d) C with hle|hle
  · apply le_trans _ (Nat.add_le_add_right (le_max_left _ _) _)
    have h₂ := congrArg (· * d) he
    have aux : R*C + C*(2*d) ≤ C*C + R*(2*d) := by
      nlinarith only [Nat.mul_le_mul_left (C-R) hle,
        Nat.sub_add_cancel hr, congrArg (· * C) (Nat.sub_add_cancel hr),
        congrArg (· * (2*d)) (Nat.sub_add_cancel hr)]
    unfold R C at aux
    unfold C at h₂
    linarith only [h, h₂, aux]
  · apply le_trans _ (Nat.add_le_add_right (le_max_right _ _) _)
    have aux := Nat.mul_le_mul_left R hle
    unfold R C at aux
    linarith only [h, aux]

variable {α : Type*} {x y : Q}

/-- Apply the refined upper bound to the last t edges of a shortest merging word. -/
theorem time_le (M : DFA α Q) (ι : X → Q) (v : List α) (π : Q → X)
    (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M) (apart : ¬ Merges M t x y)
    (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : ∀ x, d ≤ (graph M ι s x).card)
    (high : ∀ x, (graph M ι (t + Fintype.card Q) x).card ≤ d + F) :
    2*t ≤ refined (Fintype.card Q) (Fintype.card X) d F D := by
  refine (twice_le_of_sync hsync apart).trans
    (bound onto (sym M id t) (sym M ι s) (graph_subset_whole M ι v π factor budget) low ?_)
  intro q
  exact (whole_le M ι v π factor sc rank t q (π q)).trans (Nat.add_le_add_right (high _) _)

end CernyBlockRefinement
