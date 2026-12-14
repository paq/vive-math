module

public import Cerny.Mass
public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max

/-!
# Maximum Weight Simultaneously Minimizing All Letter Deficits

Assign weight 1 to vertices missed by a letter, and require inflow at least the weight elsewhere.
The deficit of each letter equals that of the all-ones weight.
When the automaton is strongly connected and some letter misses at least one vertex,
compute the pointwise maximum valid weight in finitely many update rounds.
-/

@[expose] public section

namespace CernyMass
open Finset

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev transition (M : DFA α Q) (a : α) (x : Q) := M.step x a

def Connected (M : DFA α Q) := ∀ x y, ∃ w, M.evalFrom x w = y

def HasHole (M : DFA α Q) := ∃ a y, ∀ x, M.step x a ≠ y

def Good (M : DFA α Q) (p : Q → ℕ) : Prop :=
  (∀ y, 0 < p y) ∧ ∀ a y, p y ≤ max 1 (incoming p (transition M a) y)

def holes (f : Q → Q) := (univ.filter fun y => ¬ ∃ x, f x = y).card

variable {M : DFA α Q} {p q : Q → ℕ}

theorem good_one (M : DFA α Q) : Good M (fun _ => 1) :=
  ⟨fun _ => Nat.zero_lt_one, fun _ _ => le_max_left _ _⟩

theorem incoming_mono (hle : ∀ x, p x ≤ q x) (f : Q → Q) (y : Q) :
    incoming p f y ≤ incoming q f y :=
  sum_le_sum fun z _ => hle z

theorem Good.cap (h : Good M p) {k : ℕ} (hk : 0 < k) : Good M (cap k p) := by
  refine ⟨fun y => lt_min hk (h.1 y), fun a y => ?_⟩
  have he := incoming_cap_le p (transition M a) k y
  have hy := h.2 a y
  unfold CernyMass.cap at *
  omega

theorem Good.minimal (h : Good M p) (a : α) :
    deficit p (transition M a) = holes (transition M a) := by
  refine le_antisymm ?_ (missed_le_deficit h.1 _)
  rw [holes, ← deficit_one_eq_missed]
  apply sum_le_sum
  intro y _
  have hi := incoming_mono (p := fun _ => 1) (q := p) h.1 (transition M a) y
  have hy := h.2 a y
  change p y - incoming p (transition M a) y ≤ 1 - incoming (fun _ => 1) (transition M a) y
  omega

theorem good_iff_minimal (hp : ∀ y, 0 < p y) :
    Good M p ↔ ∀ a, deficit p (transition M a) = holes (transition M a) := by
  refine ⟨fun h => h.minimal, fun he => ⟨hp, fun a y => ?_⟩⟩
  let f := transition M a
  have hcap : cap 1 p = fun _ => 1 := funext fun z => min_eq_left (hp z)
  by_contra! hlt
  have hr : (fun _ : Q => 1) y - incoming (fun _ => 1) f y <
      p y - incoming p f y := by
    by_cases h0 : incoming p f y = 0
    · change 1 - _ < _ - _
      dsimp [f] at *
      omega
    have hem : (fiber f y).Nonempty := by
      by_contra hn
      exact h0 (by simp [incoming, not_nonempty_iff_eq_empty.mp hn])
    have hu : 0 < incoming (fun _ => 1) f y := by simpa [incoming] using card_pos.mpr hem
    change 1 - _ < _ - _
    dsimp [f] at *
    omega
  have leall (z : Q) : (fun _ : Q => 1) z - incoming (fun _ => 1) f z ≤
      p z - incoming p f z := by
    simpa only [hcap] using deficit_cap_pointwise p f 1 z
  have hh : deficit (fun _ => 1) f < deficit p f :=
    sum_lt_sum (fun z _ => leall z) ⟨y, mem_univ y, hr⟩
  rw [deficit_one_eq_missed] at hh
  exact hh.ne (he a).symm

variable [Fintype α]

def totalHoles (M : DFA α Q) := ∑ a, holes (transition M a)

/-- When dropping below a height, that height can be paid by the surplus at the target vertex. -/
theorem height_drop (M : DFA α Q) (p : Q → ℕ) (x : Q) (w : List α) :
    p x - p (M.evalFrom x w) ≤ ∑ a, deficit p (transition M a) := by
  let band (a : α) (y : Q) := Ico (p y) (incoming p (transition M a) y)
  let covered := univ.biUnion fun a : α => univ.biUnion (band a)
  have sub (u : Q) (v : List α) : Ico (p (M.evalFrom u v)) (p u) ⊆ covered := by
    induction v generalizing u with
    | nil => simp
    | cons a v ih =>
      intro i hi
      rw [DFA.evalFrom_cons, mem_Ico] at hi
      by_cases h : i < p (M.step u a)
      · exact ih (M.step u a) (mem_Ico.mpr ⟨hi.1, h⟩)
      have hu : p u ≤ incoming p (transition M a) (M.step u a) :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_fiber.mpr rfl)
      exact mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨M.step u a, mem_univ _,
        mem_Ico.mpr ⟨le_of_not_gt h, hi.2.trans_le hu⟩⟩⟩
  calc
    _ = (Ico (p (M.evalFrom x w)) (p x)).card := (Nat.card_Ico _ _).symm
    _ ≤ covered.card := card_le_card (sub x w)
    _ ≤ ∑ a, (univ.biUnion (band a)).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rw [deficit_eq_surplus]
      exact card_biUnion_le.trans (le_of_eq (sum_congr rfl fun y _ => Nat.card_Ico _ _))

theorem Good.height (h : Good M p) (hsc : Connected M) (hh : HasHole M) (x : Q) :
    p x ≤ 1 + totalHoles M := by
  obtain ⟨a, y, hy⟩ := hh
  have hi : fiber (transition M a) y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz => hy z (mem_fiber.mp hz)
  have hl := h.2 a y
  simp [incoming, hi] at hl
  obtain ⟨w, hw⟩ := hsc x y
  have he := height_drop M p x w
  rw [hw] at he
  simp_rw [h.minimal] at he
  unfold totalHoles
  omega

/-- At each vertex, take the minimum of the current value and the upper bounds over all letters. -/
def relax (M : DFA α Q) (p : Q → ℕ) (y : Q) : ℕ :=
  let bounds := univ.image fun a => max 1 (incoming p (transition M a) y)
  (insert (p y) bounds).min' (insert_nonempty _ _)

theorem relax_le (M : DFA α Q) (p : Q → ℕ) (y : Q) : relax M p y ≤ p y :=
  min'_le _ _ (mem_insert_self _ _)

theorem relax_le_incoming (M : DFA α Q) (p : Q → ℕ) (a : α) (y : Q) :
    relax M p y ≤ max 1 (incoming p (transition M a) y) :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨a, mem_univ _, rfl⟩))

theorem relax_choice {y : Q} (h : relax M p y < p y) :
    ∃ a, max 1 (incoming p (transition M a) y) = relax M p y := by
  have hmem : relax M p y ∈ insert (p y)
      (univ.image fun a => max 1 (incoming p (transition M a) y)) := min'_mem _ _
  obtain ⟨a, _, he⟩ := mem_image.mp ((mem_insert.mp hmem).resolve_left h.ne)
  exact ⟨a, he⟩

theorem Good.le_relax (h : Good M p) (hle : ∀ y, p y ≤ q y) (y : Q) :
    p y ≤ relax M q y := by
  apply le_min'
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact hle y
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  exact (h.2 a y).trans (max_le_max le_rfl (incoming_mono hle _ _))

theorem Good.le_rounds (h : Good M p) (hle : ∀ y, p y ≤ q y) (i : ℕ) :
    ∀ y, p y ≤ (relax M)^[i] q y := by
  induction i with
  | zero => exact hle
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact h.le_relax ih

/-- Any decrease from the second round onward traces back to a predecessor that decreased in the previous round. -/
theorem previous_drop {y : Q} (h : relax M (relax M p) y < relax M p y) :
    ∃ z, relax M p z < p z ∧ relax M p z ≤ relax M (relax M p) y := by
  obtain ⟨a, ha⟩ := relax_choice h
  let f := transition M a
  have hlt : incoming (relax M p) f y < incoming p f y := by
    have h0 := relax_le_incoming M p a y
    unfold f
    omega
  have hex : ∃ z ∈ fiber f y, relax M p z < p z := by
    by_contra! hn
    exact hlt.not_ge (sum_le_sum hn)
  obtain ⟨z, hz, hdrop⟩ := hex
  refine ⟨z, hdrop, ?_⟩
  rw [← ha]
  exact le_trans (single_le_sum (fun _ _ => Nat.zero_le _) hz) (le_max_right _ _)

/-- If a value decreases in round i + 1, then after the update at least i + 1 vertices have values at most that value. -/
theorem drop_count (M : DFA α Q) (q : Q → ℕ) {i : ℕ} {y : Q}
    (h : (relax M)^[i+1] q y < (relax M)^[i] q y) :
    i+1 ≤ (univ.filter fun z => (relax M)^[i+1] q z ≤ (relax M)^[i+1] q y).card := by
  induction i generalizing y with
  | zero => exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  | succ i ih =>
    let p := (relax M)^[i] q
    have he : relax M (relax M p) y < relax M p y := by
      simpa only [Function.iterate_succ_apply', p] using h
    obtain ⟨x, hx, hxy⟩ := previous_drop he
    have hd : (relax M)^[i+1] q x < (relax M)^[i] q x := by
      rw [Function.iterate_succ_apply']
      exact hx
    have hc := ih hd
    let lo := univ.filter fun z => relax M p z ≤ relax M p x
    let hi := univ.filter fun z => relax M (relax M p) z ≤ relax M (relax M p) y
    have hsub : lo ⊆ hi := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (relax_le M _ z).trans ((mem_filter.mp hz).2.trans hxy)⟩
    have hlt : lo ⊂ hi := (ssubset_iff_of_subset hsub).mpr
      ⟨y, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, fun hy => he.not_ge ((mem_filter.mp hy).2.trans hxy)⟩
    have hmin : i + 1 ≤ lo.card := by
      simp only [Function.iterate_succ_apply'] at hc
      exact hc
    have hcard : i + 1 < hi.card := lt_of_le_of_lt hmin (card_lt_card hlt)
    simp only [Function.iterate_succ_apply']
    exact hcard

theorem rounds_stable (M : DFA α Q) (q : Q → ℕ) :
    relax M ((relax M)^[Fintype.card Q] q) = (relax M)^[Fintype.card Q] q := by
  funext y
  refine le_antisymm (relax_le _ _ _) (le_of_not_gt fun h => ?_)
  rw [← Function.iterate_succ_apply' (relax M) (Fintype.card Q) q] at h
  exact Nat.not_succ_le_self _ ((drop_count M q h).trans (card_le_univ _))

def canonical (M : DFA α Q) : Q → ℕ :=
  (relax M)^[Fintype.card Q] (fun _ => 1 + totalHoles M)

theorem canonical_good (M : DFA α Q) : Good M (canonical M) := by
  refine ⟨(good_one M).le_rounds (q := fun _ => 1 + totalHoles M)
    (fun _ => Nat.le_add_right _ _) _, fun a y => ?_⟩
  have he := relax_le_incoming M (canonical M) a y
  unfold canonical at *
  rwa [rounds_stable] at he

theorem canonical_greatest (hsc : Connected M) (hh : HasHole M) (h : Good M p) (x : Q) :
    p x ≤ canonical M x := h.le_rounds (q := fun _ => 1 + totalHoles M)
      (h.height hsc hh) _ x

end CernyMass
