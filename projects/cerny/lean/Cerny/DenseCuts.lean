module

public import Cerny.BlockCount
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Extracting a subset with an edge lower bound across every cut

For a symmetric relation H, let e(S,T) denote the number of ordered edges from S to T.
For a minimal U satisfying A e(U,U) > |U|² + n |U|, partitioning U into two parts and
adding the two inequalities yields a lower bound on the edges crossing the cut.
-/

@[expose] public section

namespace CernyDenseCuts

open Finset CernyBlockCount

variable {Q : Type*} [DecidableEq Q] {G H : Q → Finset Q}
variable {W Y P Z I U : Finset Q} {A n D : ℕ}

def edges (H : Q → Finset Q) (W Y : Finset Q) := ∑ x ∈ W, (H x ∩ Y).card

theorem mono (sub : ∀ x, H x ⊆ G x) (W Y : Finset Q) : edges H W Y ≤ edges G W Y :=
  sum_le_sum fun x _ => card_le_card (inter_subset_inter (sub x) (Subset.refl _))

theorem bound (f : Q → Finset Q) (W Y : Finset Q) : edges f W Y ≤ W.card * Y.card := by
  have b := sum_le_sum (s := W) fun x _ =>
    card_le_card (show f x ∩ Y ⊆ Y from inter_subset_right)
  rwa [sum_const,Nat.nsmul_eq_mul] at b

theorem flip (symm : ∀ q r, r ∈ H q ↔ q ∈ H r) (S U : Finset Q) :
    edges H S U = edges H U S := by
  unfold edges
  simp_rw [inter_comm (H _) _, card_inter_flag]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  simp only [flag, symm q r]

theorem split (H : Q → Finset Q) (Y : Finset Q) (h : Disjoint W Z) (eq : W ∪ Z = U) :
    edges H U Y = edges H W Y + edges H Z Y := by
  rw [← eq,edges,sum_union h]
  rfl

theorem square (symm : ∀ x y, y ∈ H x ↔ x ∈ H y)
    (h : Disjoint W Z) (eq : W ∪ Z = U) :
    edges H U U = edges H W W + edges H Z Z + 2 * edges H W Z := by
  rw [split H U h eq,flip symm W U,flip symm Z U,split H W h eq,split H Z h eq,flip symm Z W]
  ring

def Expands (H : Q → Finset Q) (U : Finset Q) (A : ℕ) :=
  ∀ S ⊆ U, S.card * (U \ S).card ≤ A * edges H S (U \ S)

theorem extract (symm : ∀ q r, r ∈ H q ↔ q ∈ H r)
    (dense : W.card^2 + n*W.card < A*edges H W W) :
    ∃ U ⊆ W, n < A*U.card ∧ Expands H U A ∧ 0 < edges H U U := by
  let V := W.powerset.filter fun S => S.card^2 + n*S.card < A*edges H S S
  have h : W ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),dense⟩
  obtain ⟨U,hu,low⟩ := exists_min_image V card ⟨W,h⟩
  obtain ⟨hw,gt⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp hw
  have pos : 0 < edges H U U := Nat.pos_of_mul_pos_left (by omega : 0 < A*edges H U U)
  have size : n < A*U.card := by
    have h := gt.trans_le (Nat.mul_le_mul_left A (bound H U U))
    rw [← mul_assoc] at h
    exact lt_of_not_ge fun e =>
      (Nat.not_le_of_lt h) ((Nat.mul_le_mul_right U.card e).trans (Nat.le_add_left _ _))
  refine ⟨U,sub,size,?_,pos⟩
  have small (S : Finset Q) (s : S ⊆ U) (lt : S.card < U.card) :
      A*edges H S S ≤ S.card^2+n*S.card :=
    le_of_not_gt fun he => lt.not_ge (low S (mem_filter.mpr
      ⟨mem_powerset.mpr (s.trans sub),he⟩))
  intro S hs
  have eq := card_sdiff_add_card_eq_card hs
  by_cases left : S.card = 0
  · simp [left]
  by_cases right : (U \ S).card = 0
  · simp [right]
  have l := small S hs (by omega)
  have r := small _ sdiff_subset (by omega : (U \ S).card < U.card)
  have disj : Disjoint S (U \ S) := disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp ht).2 hs
  rw [square symm disj (union_sdiff_of_subset hs)] at gt
  rw [← eq] at gt
  linarith only [gt,l,r]

theorem Expands.rest (h : Expands H U A) (sub : W ⊆ U) (non : W.Nonempty)
    (out : ∀ z ∈ W, (H z ∩ (U \ W)).card ≤ D) : (U \ W).card ≤ A*D := by
  have he := sum_le_sum out
  rw [sum_const,Nat.nsmul_eq_mul] at he
  have e := (h W sub).trans (Nat.mul_le_mul_left A he)
  rw [mul_left_comm A] at e
  exact Nat.le_of_mul_le_mul_left e (card_pos.mpr non)

/-- The complement of the set W of states taking one value is small, so if a state z takes the other value
its neighborhood is small, contradicting the single-vertex cut bound. -/
theorem Expands.exclude (h : Expands H U A) (large : A*(D + A*D)+1 < U.card)
    (sub : W ⊆ U) (non : W.Nonempty)
    (out : ∀ z ∈ W, (H z ∩ (U \ W)).card ≤ D)
    {z : Q} (hz : z ∈ U) (few : (H z ∩ W).card ≤ D) : False := by
  have rem := h.rest sub non out
  have b : H z ∩ (U \ {z}) ⊆ (H z ∩ W) ∪ (U \ W) := by
    intro q hq
    obtain ⟨e,g⟩ := mem_inter.mp hq
    by_cases c : q ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨e,c⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,c⟩)
  have up := (card_le_card b).trans ((card_union_le _ _).trans (Nat.add_le_add few rem))
  have sz : {z} ⊆ U := singleton_subset_iff.mpr hz
  have single := h _ sz
  simp only [edges,sum_singleton,card_singleton,one_mul] at single
  have close := single.trans (Nat.mul_le_mul_left A up)
  have count := card_sdiff_add_card_eq_card sz
  rw [card_singleton] at count
  omega

end CernyDenseCuts
