module

public import Cerny.Labels
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Quot

/-!
# Labeling short words by intersection size

The sets A u for short words u are sufficiently large, and any two are either nearly disjoint or nearly identical.
Taking the latter as an equivalence relation, adding a representative of a new class enlarges the union.
This bounds the number of classes and lets us move from any point to any point using only words in the class of the empty word.
-/

@[expose] public section

namespace CernyPacking

open Finset CernyLabels

universe uα

variable {α : Type uα} {X C : Type*} [Fintype X] [DecidableEq X] {K : ℕ}
variable {A : List α → Finset X} {u v w : List α}

/-- If distinct representatives have small intersections, adding each representative yields at least
4 |X| / K new points. -/
theorem union_bound (hk : 0 < K) (T : C → Finset X)
    (large : ∀ c, 5 * Fintype.card X ≤ K * (T c).card)
    (small : ∀ c d, c ≠ d → (T c ∩ T d).card * K^2 < Fintype.card X)
    (F : Finset C) (hF : F.card ≤ K) :
    F.card * (4 * Fintype.card X) ≤ (F.biUnion T).card * K := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert c F hc ih =>
    rw [card_insert_of_notMem hc] at hF ⊢
    have hle : F.card ≤ K := by omega
    have old := ih hle
    have overlap : (T c ∩ F.biUnion T).card * K ≤ Fintype.card X := by
      apply Nat.le_of_mul_le_mul_right _ hk
      rw [Nat.mul_assoc, ← pow_two, inter_biUnion]
      calc
        _ ≤ (∑ d ∈ F, (T c ∩ T d).card) * K^2 := Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ ∑ _d ∈ F, Fintype.card X := by
          rw [sum_mul]
          exact sum_le_sum fun d hd => (small c d (by rintro rfl; contradiction)).le
        _ = F.card * Fintype.card X := sum_const_nat fun _ _ => rfl
        _ ≤ Fintype.card X * K := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hle
    have total := congrArg (· * K) (card_union_add_card_inter (T c) (F.biUnion T))
    simp only [Nat.add_mul] at total
    have add := large c
    rw [Nat.mul_comm K] at add
    rw [biUnion_insert, Nat.succ_mul]
    omega

/-- The number of representatives is at most K. -/
theorem packing_bound [Fintype C] (hk : 0 < K) (hn : 0 < Fintype.card X)
    (T : C → Finset X) (large : ∀ c, 5 * Fintype.card X ≤ K * (T c).card)
    (small : ∀ c d, c ≠ d → (T c ∩ T d).card * K^2 < Fintype.card X) :
    Fintype.card C ≤ K := by
  by_contra! h
  obtain ⟨F, _, he⟩ := exists_subset_card_eq (s := (univ : Finset C))
    (n := K) (by rw [card_univ]; omega)
  have hi := (union_bound hk T large small F he.le).trans
    (Nat.mul_le_mul_right K (card_le_univ (F.biUnion T)))
  rw [he, Nat.mul_left_comm, Nat.mul_comm K] at hi
  have hp := Nat.mul_pos hn hk
  omega

def Near (K : ℕ) (U V : Finset X) : Prop :=
  Fintype.card X ≤ (U ∩ V).card * K^2

/-- The condition is imposed on words of length up to 2K before right-appending, and up to 2K+1 after. -/
structure Family (K : ℕ) (A : List α → Finset X) : Prop where
  large : ∀ u : List α, u.length ≤ 2*K+1 → 5 * Fintype.card X ≤ K * (A u).card
  dichotomy : ∀ u v : List α, u.length ≤ 2*K+1 → v.length ≤ 2*K+1 →
    (A u ∩ A v).card * K^2 < Fintype.card X ∨
    (A u \ A v).card * K ≤ Fintype.card X ∧ (A v \ A u).card * K ≤ Fintype.card X
  append : ∀ u v : List α, u.length ≤ 2*K → v.length ≤ 2*K → ∀ a : α,
    (A (u ++ [a]) ∩ A (v ++ [a])).card * K ≤ (A u ∩ A v).card * K + Fintype.card X

theorem inter_lower {U V : Finset X} (large : 5 * Fintype.card X ≤ K * U.card)
    (loss : (U \ V).card * K ≤ 2 * Fintype.card X) :
    3 * Fintype.card X ≤ (U ∩ V).card * K := by
  have total := congrArg (· * K) (card_sdiff_add_card_inter U V)
  rw [Nat.add_mul] at total
  rw [Nat.mul_comm K] at large
  omega

theorem near_of_inter {U V : Finset X} (hk : 0 < K)
    (h : Fintype.card X ≤ (U ∩ V).card * K) : Near K U V := by
  unfold Near
  rw [pow_two, ← Nat.mul_assoc]
  exact h.trans (Nat.le_mul_of_pos_right _ hk)

theorem Family.refl (h : Family K A) (hk : 0 < K) (hu : u.length ≤ 2*K+1) :
    Near K (A u) (A u) := by
  have hi := inter_lower (V := A u) (h.large u hu) (by simp)
  exact near_of_inter hk (by omega)

theorem Family.trans (h : Family K A) (hk : 0 < K) (hu : u.length ≤ 2*K+1)
    (hv : v.length ≤ 2*K+1) (hw : w.length ≤ 2*K+1)
    (huv : Near K (A u) (A v)) (hvw : Near K (A v) (A w)) : Near K (A u) (A w) := by
  have huv' := ((h.dichotomy u v hu hv).resolve_left (not_lt.mpr huv)).1
  have hvw' := ((h.dichotomy v w hv hw).resolve_left (not_lt.mpr hvw)).1
  have sub : A u \ A w ⊆ (A u \ A v) ∪ (A v \ A w) := by
    intro x hx
    obtain ⟨hxu, hxw⟩ := mem_sdiff.mp hx
    by_cases hxv : x ∈ A v
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxv, hxw⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxu, hxv⟩)
  have loss := Nat.mul_le_mul_right K ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.add_mul] at loss
  have hi := inter_lower (V := A w) (h.large u hu) (by omega)
  exact near_of_inter hk (by omega)

theorem Family.reflect (h : Family K A) (hk : 0 < K) (hu : u.length ≤ 2*K)
    (hv : v.length ≤ 2*K) (a : α)
    (he : Near K (A (u ++ [a])) (A (v ++ [a]))) : Near K (A u) (A v) := by
  have hu' : (u ++ [a]).length ≤ 2*K+1 := by simpa using Nat.succ_le_succ hu
  have hv' : (v ++ [a]).length ≤ 2*K+1 := by simpa using Nat.succ_le_succ hv
  have loss := ((h.dichotomy _ _ hu' hv').resolve_left (not_lt.mpr he)).1
  have hi := inter_lower (V := A (v ++ [a])) (h.large _ hu') (by omega)
  have le := h.append u v hu hv a
  exact near_of_inter hk (by omega)

/-- Extract the equivalence classes as a finite type C. Finiteness of the letter type is not required. -/
theorem Family.labels (h : Family K A) (hk : 0 < K) (hn : 0 < Fintype.card X) :
    ∃ (C : Type uα) (_ : Fintype C) (ℓ : List α → C), Fintype.card C ≤ K ∧
      AppendReflectsEq ℓ (2*K) ∧
      ∀ u v : List α, u.length ≤ 2*K+1 → v.length ≤ 2*K+1 →
        (ℓ u = ℓ v ↔ Near K (A u) (A v)) := by
  classical
  let W := {u : List α // u.length ≤ 2*K+1}
  let R : Setoid W := {
    r := fun u v => Near K (A u.val) (A v.val)
    iseqv := {
      refl := fun u => h.refl hk u.property
      symm := by
        intro u v huv
        unfold Near at *
        rwa [inter_comm]
      trans := fun {u v w} => h.trans hk u.property v.property w.property
    }
  }
  let T (c : Quotient R) := A c.out.val
  have eq (c d : Quotient R) (hcd : Near K (T c) (T d)) : c = d := by
    have he : Quotient.mk R c.out = Quotient.mk R d.out := Quotient.sound hcd
    rwa [Quotient.out_eq, Quotient.out_eq] at he
  have inj : Function.Injective T := by
    intro c d hcd
    apply eq
    rw [hcd]
    exact h.refl hk d.out.property
  let _ : Fintype (Quotient R) := Fintype.ofInjective T inj
  have bound : Fintype.card (Quotient R) ≤ K :=
    packing_bound hk hn T (fun c => h.large _ c.out.property)
      (fun c d ne => lt_of_not_ge fun le => ne (eq c d le))
  let ℓ (u : List α) : Quotient R :=
    if hu : u.length ≤ 2*K+1 then Quotient.mk R ⟨u, hu⟩ else Quotient.mk R ⟨[], by simp⟩
  have iff (u v : List α) (hu : u.length ≤ 2*K+1) (hv : v.length ≤ 2*K+1) :
      ℓ u = ℓ v ↔ Near K (A u) (A v) := by
    unfold ℓ
    rw [dite_eq_left hu, dite_eq_left hv]
    exact Quotient.eq
  refine ⟨Quotient R, inferInstance, ℓ, bound, ?_, iff⟩
  intro u v hu hv a he
  apply (iff u v (by omega) (by omega)).mpr
  apply h.reflect hk hu hv a
  exact (iff _ _ (by simpa using Nat.succ_le_succ hu)
    (by simpa using Nat.succ_le_succ hv)).mp he

/-- There is a short word whose set has large intersection with that of the empty word and connects two given points. -/
theorem short_return {M : DFA α X} (hk : 10 ≤ K) (h : Family K A)
    (one : ∀ x y, ∃ a, M.step x a = y)
    (sync : ∃ w : List α, ∃ z : X, ∀ x, M.evalFrom x w = z) (x y : X) :
    ∃ w : List α, w.length ≤ 2*K ∧ M.evalFrom x w = y ∧
      Fintype.card X ≤ (A [] ∩ A w).card * K^2 := by
  have hn : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨C, inst, ℓ, bound, sep, iff⟩ := h.labels (by omega) hn
  have cover := initial_covers bound sep one sync (Set.singleton_nonempty x)
  have hy : y ∈ reached M {x} ℓ (2*K) (ℓ []) := by rw [cover]; trivial
  obtain ⟨w, hw, he, z, hz, hzy⟩ := hy
  rw [Set.mem_singleton_iff.mp hz] at hzy
  exact ⟨w, hw, hzy, (iff [] w (by simp) (by omega)).mp he.symm⟩

end CernyPacking
