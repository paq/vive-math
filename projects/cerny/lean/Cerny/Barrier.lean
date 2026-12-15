module

public import Cerny.Bands
public import Cerny.Outside
public import Cerny.Trace
public import Cerny.BlockCount

/-!
# Limits of bounds retaining the initial-interval charge, and an example sequence of pairs

A lower bound on the closed-form expression has a different meaning from the actual reset threshold.
Even if the second-half area is zero, charging the first half across all ranks in the usual way still leaves a positive cost.
-/

@[expose] public section

namespace CernyBarrier

open Finset CernyOutside CernyBlockCount
open scoped Classical

/-- Cost obtained by removing the extra 10⁻⁷ margin. -/
def ideal (c g A : ℚ) := (1-c)*(g*c^2/2+(1-c^2)*A)

theorem fee (c g A : ℚ) :
    CernyBudget.total c g A = ideal c g A + (1-c)*g/10^7 := by
  unfold CernyBudget.total CernyBudget.head CernyBudget.tail ideal
  ring

theorem raw (c : ℚ) : ideal c 1 (1/8) = 1/9 + (1-3*c)^3/72 := by
  unfold ideal
  ring

/-- Maximum value when keeping the outer branch. -/
theorem outside {c : ℚ} (h : 1/2 ≤ c) :
    ideal c 1 (1/8) ≤ 7/64 ∧ ideal (1/2) 1 (1/8) = 7/64 := by
  constructor
  · have eq : 7/64 - ideal c 1 (1/8) =
        (c-1/2)*((3*c-3/4)^2+3/16)/24 := by unfold ideal; ring
    have hc : 0 ≤ c-1/2 := by linarith
    exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ (c-1/2)*((3*c-3/4)^2+3/16)/24))
  · norm_num [ideal]

theorem head_gap (c g : ℚ) :
    2*g/27 - ideal c g 0 = g*(3*c-2)^2*(3*c+1)/54 := by
  unfold ideal
  ring

/-- No matter how small the second-half bound is, keeping g fixed still leaves 2g/27. -/
theorem head_floor {c g A : ℚ} (hc : 0 ≤ c) (hg : 0 ≤ g) (ha : 0 ≤ A) :
    ideal c g 0 ≤ 2*g/27 ∧ ideal (2/3) g 0 = 2*g/27 ∧ 2*g/27 ≤ ideal (2/3) g A := by
  refine ⟨sub_nonneg.mp ?_,by unfold ideal; ring,?_⟩
  · rw [head_gap]
    positivity
  · unfold ideal
    linarith only [ha]

/-- Clip the triangle at height g. -/
def clipped (g : ℚ) := if g ≤ 1/2 then g*(1-g)/2 else 1/8

theorem low_rank {c g : ℚ} (hc : 0 ≤ c) (hg : 0 ≤ g) (hu : g ≤ 1) :
    ideal c g (clipped g) ≤ clipped g ∧ clipped g ≤ g/2 ∧
    ideal 0 g (clipped g) = clipped g := by
  have small : g/8 ≤ clipped g := by
    unfold clipped
    split
    · nlinarith
    · linarith
  have high : clipped g ≤ g/2 := by
    unfold clipped
    split
    · nlinarith [sq_nonneg g]
    · linarith
  refine ⟨?_,high,by simp [ideal]⟩
  have mid : c*(1-c) ≤ 1/4 := by nlinarith [sq_nonneg (c-1/2)]
  have pos := mul_le_mul_of_nonneg_right mid (sub_nonneg.mpr high)
  have ok : 0 ≤ clipped g - (g/2-clipped g)*(c*(1-c)) := by
    linarith only [pos,small,hg]
  unfold ideal
  linarith only [mul_nonneg hc ok]

/-! ## Finite model selecting one point per column -/

abbrev Point (m : ℕ) := Fin m × Option Bool
abbrev Key (m : ℕ) := (Fin m × Fin m) × (Bool × Bool)
def keys (m : ℕ) : Finset (Key m) :=
  (((univ : Finset (Fin m)) ×ˢ univ).filter fun p => p.1 < p.2) ×ˢ univ

theorem number (m : ℕ) : (keys m).card = 2*m*(m-1) := by
  have eq : m.choose 2 * 2 = m*(m-1) := by simpa using Nat.choose_succ_right_eq m 1
  rw [keys,card_product,card_product_filter_lt,card_univ,card_univ,Fintype.card_fin]
  simp only [Fintype.card_prod,Fintype.card_bool]
  linarith only [eq]

variable {m : ℕ}
def center (m : ℕ) : Finset (Point m) :=
  (univ : Finset (Fin m)).image fun i => (i,none)
def select (e : Key m) (i : Fin m) : Option Bool :=
  if i = e.1.1 then some e.2.1 else if i = e.1.2 then some e.2.2 else none
def row (e : Key m) : Finset (Point m) :=
  (univ : Finset (Fin m)).image fun i => (i,select e i)
def pair (e : Key m) : Finset (Point m) :=
  {(e.1.1,some e.2.1),(e.1.2,some e.2.2)}

theorem transversal (e : Key m) (i : Fin m) :
    (row e ∩ block Prod.fst i) = {(i,select e i)} := by
  ext ⟨j,b⟩
  simp [row]
  grind

theorem size_center (m : ℕ) :
    Fintype.card (Point m) = 3*m ∧ (center m).card = m := by
  constructor
  · simp [Point,Fintype.card_option,mul_comm]
  unfold center
  rw [card_image_of_injective _ (by intro a b eq; exact congrArg Prod.fst eq)]
  simp

theorem size_row (e : Key m) : (row e).card = m := by
  unfold row
  rw [card_image_of_injective _ (by intro a b eq; exact congrArg Prod.fst eq)]
  simp

theorem unique {e d : Key m} (he : e ∈ keys m) (hd : d ∈ keys m)
    (sub : pair e ⊆ row d) : e = d := by
  have lt : e.1.1 < e.1.2 := (mem_filter.mp (mem_product.mp he).1).2
  have lt' : d.1.1 < d.1.2 := (mem_filter.mp (mem_product.mp hd).1).2
  have l := sub (show (e.1.1,some e.2.1) ∈ pair e from mem_insert_self _ _)
  have r := sub (show (e.1.2,some e.2.2) ∈ pair e from
    mem_insert_of_mem (mem_singleton_self _))
  simp [row,select] at l r
  apply Prod.ext <;> apply Prod.ext <;> grind

/-- Allow cross-column edges only between two upper points in distinct columns. -/
def near (p : Point m) := univ.filter fun q : Point m =>
  p ≠ q ∧ (p.1 = q.1 ∨ p.2 ≠ none ∧ q.2 ≠ none)

theorem no_exceptions (p : Point m) :
    exceptions Prod.fst near (fun _ => ∅) p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have sub := (mem_exceptions.mp hi).2
  by_cases eq : p.1 = i
  · exact (mem_filter.mp (sub (mem_block.mpr eq))).2.1 rfl
  · have h := sub (show (i,none) ∈ block Prod.fst i from mem_block.mpr rfl)
    simp [near,eq] at h

/-- No ordering constraint is needed on the rows. -/
theorem sequence (m : ℕ) :
    ∃ A E : Fin (2*m*(m-1)) → Finset (Point m),
      Record (center m) A E ∧
      (∀ i j, (A i ∩ block Prod.fst j).card = 1) ∧
      (∀ i, ∀ p ∈ E i, ∀ q ∈ E i, p ≠ q → q ∈ near p) := by
  let f : Fin (2*m*(m-1)) ≃ ↥(keys m) :=
    (Fintype.equivFinOfCardEq (α := ↥(keys m)) (by simp [number])).symm
  let a i := (f i).val
  have mem (i) : a i ∈ keys m := (f i).property
  have ne (i) : (a i).1.1 ≠ (a i).1.2 := ne_of_lt (mem_filter.mp (mem_product.mp (mem i)).1).2
  refine ⟨fun i => row (a i),fun i => pair (a i),?_,?_,?_⟩
  · refine ⟨fun i => (size_row _).trans (size_center m).2.symm,?_,?_,?_,?_⟩
    · intro i
      exact card_pair (fun h => ne i (congrArg Prod.fst h))
    · intro i
      rw [pair,insert_subset_iff,singleton_subset_iff]
      simp [row,select,(ne i).symm]
    · intro i sub
      have h := sub (show ((a i).1.1,some (a i).2.1) ∈ pair (a i) from mem_insert_self _ _)
      simp [center] at h
    · intro i j lt sub
      exact lt.ne' (f.injective (Subtype.ext (unique (mem j) (mem i) sub)))
  · intro i j
    rw [transversal,card_singleton]
  · intro i p hp q hq npq
    simp only [pair,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp_all [near]

/-- Arithmetic cost obtained by charging this sequence length each time the rank drops.
    We do not assume the existence of an automaton that actually traverses the same sequence repeatedly. -/
theorem ratio (m : ℕ) (hm : 1 ≤ m) :
    ((2*m*(m-1)*(m-1) : ℕ) : ℚ)/(3*(m:ℚ))^3 =
      2/27*(1-1/(m:ℚ))^2 := by
  have hp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  push_cast [Nat.cast_sub hm]
  field_simp
  ring

/-- Strengthening the assumption to exact transversality for all short words is impossible in an actual automaton. -/
theorem real_machine {α Q : Type*} [Fintype Q] [DecidableEq Q] {M : DFA α Q}
    (hs : CernyReturn.Sync M) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (X B : Finset Q) (proper : ∃ y, y ∉ B) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧ (CernyTrace.pre M X B u).card ≠ 1 := by
  by_contra! all
  apply CernyTrace.no_level (X := X) hs sc proper (fun _ => 1) (c := 1) one_ne_zero
  intro u hu
  simp [all u hu]

end CernyBarrier
