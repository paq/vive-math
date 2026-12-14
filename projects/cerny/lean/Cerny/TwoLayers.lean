module

public import Cerny.Canonical
public import Cerny.Budget
public import Mathlib.Data.Fin.VecNotation

/-!
# Two layers of weights 1 and 2, and shortest paths to outer sets

Identify the maximum weight when the weight-1 layer can be traversed by a single permutation.
When the inner layer becomes empty or full while taking preimages, use a shortest path
to a specified outer set. We prove its length bound and weight preservation. Furthermore, we prove a synchronization bound
when unit transfers by words of length at most m−1 cross every cut of the inner layer.
-/

@[expose] public section

namespace CernyMass.TwoLayers

open Finset

section General

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {p q : Q → ℕ} {a : α} {x y : Q}

private theorem one_at_hole (h : Good M p) (hy : ∀ x, M.step x a ≠ y) : p y = 1 := by
  have he : fiber (transition M a) y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz => hy z (mem_fiber.mp hz)
  have h₁ := h.1 y
  have h₂ := h.2 a y
  rw [incoming, he, sum_empty] at h₂
  omega

/-- Assume at most one missing point per letter, and that surplus occurs only at weight-1 points. -/
theorem height_le_two (h : Good M p) (hc : Connected M) (hh : HasHole M)
    (holes_le : ∀ a, holes (transition M a) ≤ 1)
    (surplus : ∀ a y, p y < incoming p (transition M a) y → p y = 1)
    (x : Q) : p x ≤ 2 := by
  have step (a : α) (z : Q) (hz : p (M.step z a) ≤ 2) : p z ≤ 2 := by
    let f := transition M a
    have lo : p z ≤ incoming p f (f z) :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_fiber.mpr rfl)
    have hi : incoming p f (f z) - p (f z) ≤ 1 := by
      have hd := (h.minimal a).le.trans (holes_le a)
      rw [deficit_eq_surplus] at hd
      exact le_trans (single_le_sum (f := fun y => incoming p f y - p y)
        (fun _ _ => Nat.zero_le _) (mem_univ (f z))) hd
    have hs := surplus a (f z)
    change p (f z) < incoming p f (f z) → p (f z) = 1 at hs
    change p (f z) ≤ 2 at hz
    omega
  obtain ⟨a, y, hy⟩ := hh
  obtain ⟨w, hw⟩ := hc x y
  induction w generalizing x with
  | nil =>
    rw [DFA.evalFrom_nil] at hw
    rw [hw, one_at_hole h hy]
    decide
  | cons b w ih => exact step b x (ih _ hw)

private theorem along_cycle (h : Good M q) (ha : Function.Injective (transition M a))
    (hx : q x = 1) (j : ℕ) : q (M.evalFrom x (List.replicate j a)) = 1 := by
  induction j generalizing x with
  | zero => exact hx
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    apply ih
    have he : fiber (transition M a) (transition M a x) = {x} := by
      ext; simp [ha.eq_iff]
    have ho := h.2 a (transition M a x)
    rw [incoming, he, sum_singleton, hx] at ho
    exact le_antisymm ho (h.1 _)

/-- Any other predecessor of a weight-2 point, if it exists, must have weight 1. -/
private theorem step_le (h : Good M p) (g : Good M q)
    (base : ∀ z, p z = 1 → q z = 1)
    (hi : incoming p (transition M a) (M.step x a) = p (M.step x a))
    (two : p (M.step x a) = 2) (hx : q x ≤ p x) : q (M.step x a) ≤ p (M.step x a) := by
  let f := transition M a
  have le : incoming q f (f x) ≤ incoming p f (f x) := by
    apply sum_le_sum
    intro z hz
    by_cases he : z = x
    · exact he ▸ hx
    have sub : {z, x} ⊆ fiber f (f x) := by simp [insert_subset_iff, mem_fiber.mp hz]
    have pair := sum_le_sum_of_subset (f := p) sub
    rw [sum_insert (notMem_singleton.mpr he), sum_singleton] at pair
    change p z + p x ≤ incoming p (transition M a) (M.step x a) at pair
    have h₁ := h.1 x
    have h₂ := h.1 z
    have hz₁ : p z = 1 := by omega
    exact (base z hz₁).le.trans h₂
  exact (g.2 a (f x)).trans (max_le (h.1 _) (le.trans hi.le))

/-- If iterating the permutation A from one missing point visits all weight-1 points
    and the inflow is exact on the weight-2 layer, then this two-layer weight is maximal. -/
theorem canonical_eq [Fintype α] (h : Good M p) (hc : Connected M)
    (htwo : ∀ x, p x ≤ 2)
    (hexact : ∀ a y, p y = 2 → incoming p (transition M a) y = 2)
    (hole : ∀ z, M.step z a ≠ x)
    {A : α} (perm : Function.Injective (transition M A))
    (cycle : ∀ z, p z = 1 → ∃ j, M.evalFrom x (List.replicate j A) = z) :
    canonical M = p := by
  have g := canonical_good M
  have base (z : Q) (hz : p z = 1) : canonical M z = 1 := by
    obtain ⟨j, rfl⟩ := cycle z hz
    exact along_cycle g perm (one_at_hole g hole) j
  have upper (w : List α) (z : Q) (hz : canonical M z ≤ p z) :
      canonical M (M.evalFrom z w) ≤ p (M.evalFrom z w) := by
    induction w generalizing z with
    | nil => exact hz
    | cons b w ih =>
      rw [DFA.evalFrom_cons]
      apply ih
      by_cases e : p (M.step z b) = 1
      · exact (base _ e).le.trans (h.1 _)
      have he : p (M.step z b) = 2 := by
        have := htwo (M.step z b)
        have := h.1 (M.step z b)
        omega
      exact step_le h g base ((hexact b _ he).trans he.symm) he hz
  funext y
  refine le_antisymm ?_ (canonical_greatest hc ⟨a, x, hole⟩ h y)
  obtain ⟨w, rfl⟩ := hc x y
  exact upper w x ((one_at_hole g hole).le.trans (h.1 x))

/-! ## Shortest path from the inner layer R to a target T -/

variable {R T D : Finset Q} {w : List α}

def Hit (M : DFA α Q) (R T : Finset Q) (w : List α) : Prop :=
  ∃ x ∈ R, M.evalFrom x w ∈ T

omit [Fintype Q] [DecidableEq Q] in
private theorem exit (hd : Disjoint R T) (h : Hit M R T w) :
    ∃ z ∈ R, ∃ a, M.step z a ∉ R := by
  obtain ⟨z, hz, ht⟩ := h
  induction w generalizing z with
  | nil => exact (disjoint_left.mp hd hz ht).elim
  | cons a w ih =>
    by_cases he : M.step z a ∈ R
    · exact ih _ he ht
    exact ⟨z, hz, a, he⟩

omit [DecidableEq Q] in
theorem short_hit (M : DFA α Q) (R T : Finset Q) (hd : Disjoint R T)
    (h : ∃ w, Hit M R T w) :
    ∃ w, Hit M R T w ∧ w.length + R.card + T.card ≤ Fintype.card Q + 1 := by
  classical
  obtain ⟨v, hv⟩ := h
  obtain ⟨z, hz, a, he⟩ := exit hd hv
  by_cases ht : M.step z a ∈ T
  · refine ⟨[a], ⟨z, hz, ht⟩, ?_⟩
    have hc := card_le_univ (R ∪ T)
    rw [card_union_of_disjoint hd] at hc
    simp only [List.length_singleton]
    omega
  have hd' : Disjoint (insert (M.step z a) R) T := disjoint_insert_left.mpr ⟨ht, hd⟩
  obtain ⟨x, hx, hvx⟩ := hv
  obtain ⟨w, ⟨y, hy, hw⟩, hl⟩ := short_hit M (insert (M.step z a) R) T hd'
    ⟨v, x, mem_insert_of_mem hx, hvx⟩
  rw [card_insert_of_notMem he] at hl
  rcases mem_insert.mp hy with e | h
  · subst y
    exact ⟨a :: w, ⟨z, hz, hw⟩, by rw [List.length_cons]; omega⟩
  exact ⟨w, ⟨y, h, hw⟩, by omega⟩
termination_by Fintype.card Q - R.card
decreasing_by
  classical
  have hc := card_le_univ (insert (M.step z a) R)
  rw [card_insert_of_notMem he] at hc ⊢
  omega

def First (M : DFA α Q) (R T : Finset Q) (w : List α) : Prop :=
  Hit M R T w ∧ ∀ v, Hit M R T v → w.length ≤ v.length

omit [DecidableEq Q] in
theorem first_exists (hd : Disjoint R T) (h : ∃ w, Hit M R T w) :
    ∃ w, First M R T w ∧ w.length + R.card + T.card ≤ Fintype.card Q + 1 := by
  classical
  obtain ⟨v, hv, hl⟩ := short_hit M R T hd h
  have ex : ∃ i, ∃ u, Hit M R T u ∧ u.length = i := ⟨_, v, hv, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec ex
  have least (u) (hu : Hit M R T u) : w.length ≤ u.length :=
    he.le.trans (Nat.find_min' ex ⟨u, hu, rfl⟩)
  exact ⟨w, ⟨hw, least⟩, by have := least v hv; omega⟩

omit [DecidableEq Q] in
/-- If multiple points just outside R are reachable in 1 step, shorten the upper bound for distances ≥ 2. -/
theorem First.via_heads (hw : First M R T w) (hd : Disjoint R T)
    (sep : Disjoint R D) (step : ∀ y ∈ D, ∃ x ∈ R, ∃ a, M.step x a = y) :
    w.length ≤ 1 ∨ w.length + R.card + T.card + D.card ≤ Fintype.card Q + 2 := by
  classical
  by_cases hdt : Disjoint D T
  · right
    obtain ⟨x, hx, ht⟩ := hw.1
    obtain ⟨v, ⟨y, hy, hv⟩, hl⟩ := short_hit M (R ∪ D) T
      (disjoint_union_left.mpr ⟨hd, hdt⟩) ⟨w, x, mem_union_left _ hx, ht⟩
    rw [card_union_of_disjoint sep] at hl
    rcases mem_union.mp hy with hr | hh
    · have := hw.2 v ⟨y, hr, hv⟩
      omega
    obtain ⟨z, hz, a, rfl⟩ := step y hh
    have := hw.2 (a :: v) ⟨z, hz, hv⟩
    rw [List.length_cons] at this
    omega
  obtain ⟨y, hy, ht⟩ := not_disjoint_iff.mp hdt
  obtain ⟨z, hz, a, rfl⟩ := step y hy
  exact Or.inl (hw.2 [a] ⟨z, hz, ht⟩)

/-! ## Preimages at the boundary -/

def back (M : DFA α Q) (w : List α) (T : Finset Q) : Finset Q :=
  univ.filter fun x => M.evalFrom x w ∈ T

@[simp] theorem mem_back : x ∈ back M w T ↔ M.evalFrom x w ∈ T := by simp [back]

/-- Any letter leaving R sends 2 source points to the same target. -/
def PairEntry (M : DFA α Q) (R : Finset Q) : Prop :=
  ∀ a, (∀ x ∈ R, M.step x a ∈ R) ∨
    ∃ y ∉ R, ∃ D ⊆ R, D.card = 2 ∧ (∀ x ∈ D, M.step x a = y) ∧
      ∀ x ∈ R, x ∉ D → M.step x a ∈ R

private theorem mass_of_short (bal : ∀ a y, y ∉ R → incoming p (transition M a) y = p y)
    (least : ∀ v, Hit M R T v → w.length ≤ v.length) :
    ∑ x ∈ back M w T, p x = ∑ x ∈ T, p x := by
  induction w with
  | nil =>
    have h : back M [] T = T := by ext; simp
    rw [h]
  | cons a w ih =>
    have out (y : Q) (hy : y ∈ back M w T) : y ∉ R := by
      intro hr
      exact (Nat.not_succ_le_self _) (least w ⟨y, hr, mem_back.mp hy⟩)
    have hb : back M (a :: w) T =
        univ.filter (fun x => transition M a x ∈ back M w T) := by
      ext; simp [transition]
    calc
      _ = ∑ y ∈ back M w T, incoming p (transition M a) y := by
        rw [hb]; simp only [incoming, fiber, sum_fiberwise_eq_sum_filter]
      _ = ∑ y ∈ back M w T, p y := sum_congr rfl fun y hy => bal a y (out y hy)
      _ = _ := ih fun v hv => (Nat.le_succ _).trans (least v hv)

/-- When T lies entirely outside, the preimage along the shortest path preserves weight and creates 2 points in R. -/
theorem First.low (hw : First M R T w) (hd : Disjoint R T) (pair : PairEntry M R)
    (bal : ∀ a y, y ∉ R → incoming p (transition M a) y = p y) :
    (∑ x ∈ back M w T, p x) = ∑ x ∈ T, p x ∧ (R ∩ back M w T).card = 2 := by
  refine ⟨mass_of_short bal hw.2, ?_⟩
  obtain ⟨x, hx, ht⟩ := hw.1
  cases w with
  | nil => exact (disjoint_left.mp hd hx ht).elim
  | cons a w =>
    have out (z : Q) (hz : M.evalFrom z w ∈ T) : z ∉ R :=
      fun hr => (Nat.not_succ_le_self _) (hw.2 w ⟨z, hr, hz⟩)
    have he := out (M.step x a) ht
    rcases pair a with hin | ⟨y, _, D, sub, hc, same, rest⟩
    · exact (he (hin x hx)).elim
    have hD : x ∈ D := by_contra fun h => he (rest x hx h)
    rw [DFA.evalFrom_cons, same x hD] at ht
    have eq : R ∩ back M (a :: w) T = D := by
      ext z
      rw [mem_inter, mem_back, DFA.evalFrom_cons]
      exact ⟨fun ⟨hr, hz⟩ => by_contra fun h => out _ hz (rest z hr h),
        fun hz => ⟨sub hz, by rw [same z hz]; exact ht⟩⟩
    rw [eq, hc]

/-- Taking the preimage of the complement removes 2 points from R. -/
theorem First.high (hw : First M R T w) (hd : Disjoint R T) (pair : PairEntry M R)
    (bal : ∀ a y, y ∉ R → incoming p (transition M a) y = p y) :
    (∑ x ∈ back M w Tᶜ, p x) = ∑ x ∈ Tᶜ, p x ∧ (R ∩ back M w Tᶜ).card + 2 = R.card := by
  obtain ⟨hm, hc⟩ := hw.low hd pair bal
  have hb : back M w Tᶜ = univ \ back M w T := by ext; simp
  have hs : Tᶜ = univ \ T := by ext; simp
  have hi : R ∩ back M w Tᶜ = R \ (R ∩ back M w T) := by
    ext z; by_cases hz : z ∈ R <;> simp [hz]
  constructor
  · have h₁ := sum_sdiff (f := p) (subset_univ (back M w T))
    have h₂ := sum_sdiff (f := p) (subset_univ T)
    rw [hb, hs]
    omega
  · rw [hi, ← hc, card_sdiff_add_card_eq_card inter_subset_left]

/-! ## When transfers of length at most m−1 cross every inner cut -/

def wt (R : Finset Q) (x : Q) : ℕ := if x ∈ R then 1 else 2

def mass (R S : Finset Q) := ∑ x ∈ S, wt R x

variable {S : Finset Q} {m k : ℕ}

omit [Fintype Q] in
theorem mass_card (R S : Finset Q) : mass R S + (R ∩ S).card = 2 * S.card := by
  have h : (R ∩ S).card = ∑ x ∈ S, if x ∈ R then 1 else 0 := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
    congr 1; ext; simp [and_comm]
  rw [h, mass, ← sum_add_distrib, sum_const_nat (m := 2), Nat.mul_comm]
  intro x _
  by_cases he : x ∈ R <;> simp [wt, he]

theorem back_append (M : DFA α Q) (u v : List α) (S : Finset Q) :
    back M (u ++ v) S = back M u (back M v S) := by
  ext; simp [DFA.evalFrom_of_append]

/-- For every nonempty proper subset of R, there is a short word transferring 1 unit from outside into it. -/
def Crosses (M : DFA α Q) (R : Finset Q) : Prop :=
  ∀ P ⊆ R, 0 < P.card → P.card < R.card →
    ∃ w : List α, w.length < R.card ∧ ∃ s ∈ P, ∃ r ∈ R, r ∉ P ∧
      Move (wt R) (fun q => M.evalFrom q w) s r

theorem Crosses.grow (cross : Crosses M R)
    (hp : 0 < (R ∩ S).card) (hp' : (R ∩ S).card < R.card) :
    ∃ w, w.length < R.card ∧ mass R (back M w S) = mass R S + 1 := by
  obtain ⟨w, hl, s, hs, r, hr, hn, h⟩ := cross _ inter_subset_left hp hp'
  have hs' := (mem_inter.mp hs).2
  have hr' : r ∉ S := fun h => hn (mem_inter.mpr ⟨hr, h⟩)
  exact ⟨w, hl, by simpa [mass, back, hs', hr'] using h.preimage S⟩

structure System (M : DFA α Q) (R : Finset Q) : Prop where
  pair : PairEntry M R
  bal : ∀ a y, y ∉ R → incoming (wt R) (transition M a) y = wt R y
  reach : ∀ y ∉ R, ∃ w, Hit M R {y} w
  cross : Crosses M R

namespace System

open CernyBridge

private theorem path (h : System M R) (hd : Disjoint R T) (ht : 0 < T.card) :
    ∃ w, First M R T w ∧ w.length + R.card + T.card ≤ Fintype.card Q + 1 := by
  obtain ⟨y, hy⟩ := card_pos.mp ht
  obtain ⟨w, z, hz, he⟩ := h.reach y (disjoint_left.mp hd.symm hy)
  apply first_exists hd
  exact ⟨w, z, hz, mem_singleton.mp he ▸ hy⟩

/-- Shift the indices of the existing extra budget: assign k−t+1 steps to the empty side t = 2, …, k
    and t+1 steps to the full side t = 0, …, k−1. -/
private theorem recover (h : System M R) (hm : 3 ≤ m) (hr : R.card = m)
    (hn : Fintype.card Q = m + k)
    (hlo : 3 ≤ mass R S) (hhi : mass R S < m + 2*k) :
    ∃ w, w.length ≤ extra (m-2) (k+1) true (mass R S) ∧ mass R (back M w S) = mass R S ∧
      0 < (R ∩ back M w S).card ∧ (R ∩ back M w S).card < R.card := by
  have card := mass_card R S
  by_cases hd : Disjoint R S
  · have he : (R ∩ S).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hd)
    obtain ⟨w, hw, hl⟩ := h.path hd (by omega)
    obtain ⟨hs, hc⟩ := hw.low hd h.pair h.bal
    refine ⟨w, ?_, hs, by omega, by omega⟩
    have bound := low_extra (m := m-2) (k := k+1) (t := S.card) true (by omega) (by omega)
    rw [show mass R S = 2 * S.card by omega]
    simp only [ite_true] at bound
    omega
  by_cases sub : R ⊆ S
  · have he : R ∩ S = R := inter_eq_left.mpr sub
    rw [he] at card
    have hsize := card_le_card sub
    have hc := card_compl S
    have hd' : Disjoint R Sᶜ := disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (sub hx)
    obtain ⟨w, hw, hl⟩ := h.path hd' (by omega)
    obtain ⟨hs, hc'⟩ := hw.high hd' h.pair h.bal
    rw [compl_compl] at hs hc'
    refine ⟨w, ?_, hs, by omega, by omega⟩
    have bound := high_extra (m := m-2) (k := k+1) (t := S.card-m+1)
      true (by omega) (by omega)
    rw [show m-2+2*(S.card-m+1) = mass R S by omega] at bound
    simp only [ite_true] at bound
    omega
  have hpos : 0 < (R ∩ S).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
  have hlt : (R ∩ S).card < R.card :=
    lt_of_not_ge fun hle => sub (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hle))
  have empty : back M [] S = S := by ext; simp
  exact ⟨[], Nat.zero_le _, by rw [empty], by rw [empty]; exact hpos, by rw [empty]; exact hlt⟩

private theorem budget (hm : 3 ≤ m) (hk : 1 ≤ k) :
    m + (∑ i ∈ Ico 3 (m+2*k), (m-1 + extra (m-2) (k+1) true i)) + (m-2) =
      (m+k-1)^2 := by
  have hsum : ∑ i ∈ Ico 3 (m+2*k), extra (m-2) (k+1) true i = k*k := by
    unfold extra
    rw [sum_comm, sum_const_nat (m := k), card_range, Nat.add_sub_cancel]
    intro i hi
    have hi' := mem_range.mp hi
    have hl : 2 * (i+2) ∈ Ico 3 (m+2*k) := mem_Ico.mpr (by omega)
    have hh : m-2+2*(i+1) ∈ Ico 3 (m+2*k) := mem_Ico.mpr (by omega)
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp [hl, hh]; omega
  rw [sum_add_distrib, hsum, sum_const_nat (m := m-1) (fun _ _ => rfl), Nat.card_Ico]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3+a+2*k-3 = a+2*k by omega, show 3+a-1 = a+2 by omega,
    show 3+a-2 = a+1 by omega, show 3+a+k-1 = a+k+2 by omega]
  ring

/-- If transfers crossing every inner cut take at most m−1 steps, then even if another cycle remains outside,
    the synchronization bound is shortened by m−2 steps. No single letter traversing the inner layer is assumed. -/
theorem short_reset (h : System M R) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (hr : R.card = m) (hn : Fintype.card Q = m+k) :
    ∃ w : List α, (∃ y, ∀ x, M.evalFrom x w = y) ∧ w.length + (m-2) ≤ (m+k-1)^2 := by
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < Rᶜ.card by rw [card_compl]; omega)
  obtain ⟨v, hv⟩ := h.reach z (mem_compl.mp hz)
  have hd : Disjoint R {z} := disjoint_singleton_right.mpr (mem_compl.mp hz)
  obtain ⟨x, hx, a, hy⟩ := exit hd hv
  let y := M.step x a
  have hd' : Disjoint R {y} := disjoint_singleton_right.mpr hy
  have ha : First M R {y} [a] := by
    refine ⟨⟨x, hx, mem_singleton_self _⟩, ?_⟩
    rintro (_ | ⟨b, u⟩) ⟨q, hq, he⟩
    · exact (disjoint_left.mp hd' hq he).elim
    · simp
  obtain ⟨he, hc⟩ := ha.low hd' h.pair h.bal
  have h₂ : mass R (back M [a] {y}) = 2 := by
    rw [mass, he, sum_singleton, wt, ite_eq_right hy]
  have steps (j : ℕ) (lo : 3 ≤ j) (hi : j ≤ m+2*k) :
      ∃ w, mass R (back M w {y}) = j ∧
        w.length ≤ m + ∑ i ∈ Ico 3 j, (m-1 + extra (m-2) (k+1) true i) := by
    induction j, lo using Nat.le_induction with
    | base =>
      obtain ⟨u, hl, hg⟩ := h.cross.grow (S := back M [a] {y}) (by omega) (by omega)
      exact ⟨u ++ [a], by rw [back_append, hg, h₂], by simp; omega⟩
    | succ j hj ih =>
      obtain ⟨w, hw, hl⟩ := ih (by omega)
      obtain ⟨u, hu, hu', hp, hp'⟩ := h.recover (S := back M w {y}) hm hr hn (by omega) (by omega)
      obtain ⟨v, hv, hg⟩ := h.cross.grow hp hp'
      refine ⟨v ++ (u ++ w), by rw [back_append, back_append, hg, hu', hw], ?_⟩
      rw [hw] at hu
      rw [List.length_append, List.length_append, sum_Ico_succ_top hj]
      omega
  obtain ⟨w, hw, hl⟩ := steps (m+2*k) (by omega) le_rfl
  refine ⟨w, ⟨y, fun z => ?_⟩, (Nat.add_le_add_right hl _).trans_eq (budget hm hk)⟩
  have hcard := mass_card R (back M w {y})
  have hsize := card_le_univ (back M w {y})
  have hunion := card_le_univ (R ∪ back M w {y})
  have hsum := card_union_add_card_inter R (back M w {y})
  have hall := (back M w {y}).eq_univ_of_card (by omega)
  exact mem_singleton.mp (mem_back.mp (show z ∈ back M w {y} by rw [hall]; exact mem_univ _))

end System

end General

/-! ## A 5-state example without a permutation letter -/

namespace Example

def R : Finset (Fin 5) := {0, 1, 2}

def M : DFA (Fin 3) (Fin 5) where
  step x a := (![![3, 2, 3, 0, 4], ![4, 4, 0, 3, 1], ![1, 3, 3, 2, 4]] :
    Fin 3 → Fin 5 → Fin 5) a x
  start := 0
  accept := ∅

private def s : Fin 3 → Fin 5 := ![0, 1, 2]
private def r : Fin 3 → Fin 5 := ![1, 2, 0]

private theorem moves : ∀ a, Move (wt R) (transition M a) (s a) (r a) := by
  unfold Move; decide

theorem system : System M R := by
  constructor
  · intro a
    let heads : Fin 3 → Fin 5 := ![3, 4, 3]
    let pairs : Fin 3 → Finset (Fin 5) := ![{0, 2}, {0, 1}, {1, 2}]
    refine Or.inr ⟨heads a, ?_, pairs a, ?_, ?_, ?_, ?_⟩ <;> revert a <;> decide
  · decide
  · intro y hy
    have he : ∀ z ∉ R, ∃ a, M.step 0 a = z := by decide
    obtain ⟨a, rfl⟩ := he y hy
    exact ⟨[a], 0, by decide, mem_singleton_self _⟩
  · intro P sub hp lt
    have cut : ∃ a, s a ∈ P ∧ r a ∉ P := by
      by_contra! no
      have h₀ : 0 ∈ P → 1 ∈ P := no 0
      have h₁ : 1 ∈ P → 2 ∈ P := no 1
      have h₂ : 2 ∈ P → 0 ∈ P := no 2
      obtain ⟨x, hx⟩ := card_pos.mp hp
      have h : 0 ∈ P := by
        have hr := sub hx
        simp [R] at hr
        rcases hr with rfl | rfl | rfl
        · exact hx
        · exact h₂ (h₁ hx)
        · exact h₂ hx
      exact lt.not_ge (card_le_card (by simp [R, insert_subset_iff, h, h₀ h, h₁ (h₀ h)]))
    obtain ⟨a, hs, hr⟩ := cut
    have mem : ∀ b, r b ∈ R := by decide
    exact ⟨[a], show 1 < R.card by decide, s a, hs, r a, mem a, hr, moves a⟩

theorem short_reset :
    ∃ w : List (Fin 3), (∃ y, ∀ x, M.evalFrom x w = y) ∧ w.length ≤ 15 := by
  obtain ⟨w, h, hl⟩ := system.short_reset (m := 3) (k := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨w, h, by omega⟩

end Example

end CernyMass.TwoLayers
