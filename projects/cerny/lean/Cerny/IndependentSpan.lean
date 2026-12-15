module

public import Cerny.OrbitSpan
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linear span of independent sets in the merge graph

Let V M r t be the rational linear span of indicator vectors of r-element sets
that do not merge within time t. Single-letter action maps the space at time t+1
into the space at time t; if consecutive spaces coincide, the space is also
closed under any reset word.

Given a word v of rank r, at time |v| the coordinate sums on all fibers are
equal, so the dimension is at most n−r+1. For r ≥ 2, the unit vector at the
synchronizing target lies outside this space, so the dimension drops at every
step while an independent set remains.
-/

@[expose] public section

namespace CernyIndependentSpan

open Finset CernyRanks CernyReturn CernyThreshold CernyOrbitSpan

variable {α Q : Type*} (M : DFA α Q) {r t a : ℕ} {S T : Finset Q}

/-- Independent set of size r in the merge graph G_t. -/
structure Independent (r t : ℕ) (S : Finset Q) : Prop where
  card : S.card = r
  ind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M t x y

theorem Independent.mono {M : DFA α Q} (h : Independent M r t S) (ha : a ≤ t) :
    Independent M r a S :=
  ⟨h.card, fun x hx y hy ne m => h.ind x hx y hy ne (m.mono ha)⟩

variable [DecidableEq Q]

/-- Indicator vector of the set S. -/
def row (S : Finset Q) : Q → ℚ := ∑ x ∈ S, Pi.single x 1

theorem row_apply (S : Finset Q) (x : Q) : row S x = if x ∈ S then 1 else 0 := by
  simp [row, Finset.sum_apply, Pi.single_apply]

private theorem row_ne_zero (h : 0 < S.card) : row S ≠ 0 := by
  obtain ⟨q, hq⟩ := card_pos.mp h
  intro e
  simpa [row_apply, hq] using congrFun e q

/-- Linear span of the indicator vectors of all independent sets of size r. -/
def V (r t : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {x | ∃ S, Independent M r t S ∧ row S = x}

theorem Independent.mem {M : DFA α Q} (h : Independent M r t S) : row S ∈ V M r t :=
  Submodule.subset_span ⟨S, h, rfl⟩

theorem antitone (ha : a ≤ t) : V M r t ≤ V M r a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, h, rfl⟩
  exact (h.mono ha).mem

variable [Fintype Q]

/-- Word action summing weights over colliding images. -/
def push (w : List α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun x := ∑ q, x q • Pi.single (M.evalFrom q w) (1 : ℚ)
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

theorem push_single (w : List α) (q : Q) :
    push M w (Pi.single q 1) = Pi.single (M.evalFrom q w) 1 := by
  simp [push, Pi.single_apply, ite_smul]

theorem push_row (w : List α) (S : Finset Q) :
    push M w (row S) = ∑ x ∈ S, Pi.single (M.evalFrom x w) 1 := by
  simp only [row, map_sum, push_single]

theorem push_independent {w : List α} (h : Independent M r t S) (len : w.length + a ≤ t) :
    push M w (row S) = row (run M S w) ∧ Independent M r a (run M S w) := by
  have size := card_run_of_independent M h.ind (show w.length ≤ t by omega)
  refine ⟨?_, size.trans h.card, ?_⟩
  · rw [push_row, row, run, sum_image (card_image_iff.mp size)]
  · intro x hx y hy ne m
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact h.ind p hp q hq (fun e => ne (congrArg (fun z => M.evalFrom z w) e))
      (m.prepend w len)

theorem push_mem {w : List α} (len : w.length + a ≤ t) {x : Q → ℚ} (hx : x ∈ V M r t) :
    push M w x ∈ V M r a := by
  suffices V M r t ≤ (V M r a).comap (push M w) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨S, h, rfl⟩
  change push M w (row S) ∈ V M r a
  obtain ⟨e, h'⟩ := push_independent M h len
  exact e.symm ▸ h'.mem

/-- If consecutive spaces coincide, the unit vector at the synchronizing target lies in the space. -/
theorem single_of_eq (hr : 0 < r) (h : Independent M r t S)
    (eq : V M r (t+1) = V M r t) {w : List α} {q : Q}
    (reset : ∀ x, M.evalFrom x w = q) : Pi.single q 1 ∈ V M r t := by
  have closed (u : List α) : push M u (row S) ∈ V M r t := by
    induction u using List.reverseRecOn with
    | nil =>
      rw [push_row]
      simpa only [DFA.evalFrom_nil, row] using h.mem
    | append_singleton u b ih =>
      have step := push_mem M (w := [b]) (a := t) (t := t+1) (by simp [Nat.add_comm])
        (show push M u (row S) ∈ V M r (t+1) by rw [eq]; exact ih)
      simpa only [push_row, map_sum, push_single, DFA.evalFrom_of_append] using step
  have ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  apply (V M r t).smul_mem_iff ne |>.mp
  simpa only [push_row, reset, sum_const, h.card, Nat.cast_smul_eq_nsmul]
    using closed w

/-- Under strong connectivity, the only space where the dimension can stall while an independent set remains is the full space. -/
theorem eq_top_of_eq (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 < r) (h : Independent M r t S) (eq : V M r (t+1) = V M r t) :
    V M r t = ⊤ := by
  obtain ⟨w, p, hw⟩ := hs
  apply top_unique
  intro x _
  have repr : x = ∑ q, x q • Pi.single q (1 : ℚ) := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [repr]
  apply Submodule.sum_mem
  intro q _
  obtain ⟨u, hu⟩ := sc p q
  exact (V M r t).smul_mem _ (single_of_eq M hr h eq (w := w ++ u)
    fun z => by rw [DFA.evalFrom_of_append, hw, hu])

private theorem decrease (h : Independent M r t S) (ha : a ≤ t)
    (strict : ∀ i, a ≤ i → Independent M r i S → V M r (i+1) ≠ V M r i) :
    Module.finrank ℚ (V M r t) + (t-a) ≤ Module.finrank ℚ (V M r a) := by
  induction t, ha using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := h.mono (Nat.le_succ i)
    have lt : Module.finrank ℚ (V M r (i+1)) < Module.finrank ℚ (V M r i) := by
      by_contra! le
      exact strict i hi prev (Submodule.eq_of_le_of_finrank_le (antitone M (Nat.le_succ i)) le)
    have := ih prev
    omega

/-- If the space at time a is a proper subspace, the dimension drops at every step up to any time t with an independent set. -/
theorem dim_le (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 < r) (h : Independent M r t S) (ha : a ≤ t) (proper : V M r a ≠ ⊤) :
    Module.finrank ℚ (V M r t) + (t-a) ≤ Module.finrank ℚ (V M r a) := by
  apply decrease M h ha
  intro i hi hiS eq
  exact proper (top_unique ((eq_top_of_eq M hs sc hr hiS eq).symm.le.trans (antitone M hi)))

variable {v : List α}

/-- The coordinate sum takes the same value on every fiber of a rank-r word. -/
theorem fiber_eq (rank : (states M v).card = r) {x : Q → ℚ} (hx : x ∈ V M r v.length)
    {y z : Q} (hy : y ∈ states M v) (hz : z ∈ states M v) :
    push M v x y = push M v x z := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T, hT, rfl⟩ := h
    obtain ⟨e, h'⟩ := push_independent M hT (a := 0) le_rfl
    have sub : run M T v ⊆ states M v := image_subset_image (subset_univ _)
    rw [e, eq_of_subset_of_card_le sub (rank.trans h'.card.symm).le]
    simp [row_apply, hy, hz]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [map_add, Pi.add_apply, ih₁, ih₂]
  | smul _ _ _ ih => simp only [map_smul, Pi.smul_apply, ih]

private theorem no_single (hr : 2 ≤ r) (rank : (states M v).card = r) (q : Q) :
    Pi.single q 1 ∉ V M r v.length := by
  intro hx
  have hy : M.evalFrom q v ∈ states M v := mem_image.mpr ⟨q, mem_univ _, rfl⟩
  obtain ⟨z, hz, ne⟩ := exists_mem_ne (show 1 < (states M v).card by omega) (M.evalFrom q v)
  have e := fiber_eq M rank hx hy hz
  rw [push_single, Pi.single_eq_same, Pi.single_eq_of_ne ne] at e
  exact one_ne_zero e

/-- Even after erasing r−1 coordinates of an independent set S and keeping one,
equal fiber sums determine the erased coordinates. -/
theorem dim_at_rank (hr : 0 < r) (rank : (states M v).card = r)
    (h : Independent M r v.length S) :
    Module.finrank ℚ (V M r v.length) ≤ Fintype.card Q - r + 1 := by
  obtain ⟨s, hs⟩ := card_pos.mp (hr.trans_eq h.card.symm)
  let U := (S.erase s)ᶜ
  let f : V M r v.length →ₗ[ℚ] (↥U → ℚ) :=
    { toFun := fun x u => x.val u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have zero (q : Q) (hq : q ∈ U) : x.val q = 0 := congrFun hx ⟨q, hq⟩
    have injS : Set.InjOn (fun q => M.evalFrom q v) ↑S :=
      card_image_iff.mp (card_run_of_independent M h.ind le_rfl)
    have coord (q : Q) (hq : q ∈ S) : push M v x.val (M.evalFrom q v) = x.val q := by
      change (∑ p, x.val p • Pi.single (M.evalFrom p v) (1 : ℚ)) _ = _
      rw [Finset.sum_apply, sum_eq_single q]
      · simp
      · intro p _ ne
        by_cases hp : p ∈ S
        · have diff : M.evalFrom q v ≠ M.evalFrom p v := fun e => ne (injS hp hq e.symm)
          rw [Pi.smul_apply, Pi.single_eq_of_ne diff, smul_zero]
        · rw [zero p (by simp [U, hp]), zero_smul, Pi.zero_apply]
      · simp
    have hit (q : Q) : M.evalFrom q v ∈ states M v := mem_image.mpr ⟨q, mem_univ _, rfl⟩
    apply Subtype.ext
    funext q
    by_cases hq : q ∈ S
    · exact (coord q hq).symm.trans ((fiber_eq M rank x.property (hit q) (hit s)).trans
        ((coord s hs).trans (zero s (by simp [U]))))
    · exact zero q (by simp [U, hq])
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_coe, show U = (S.erase s)ᶜ from rfl,
    card_compl, card_erase_of_mem hs, h.card] at bound
  have size : r ≤ Fintype.card Q := h.card.symm.le.trans (card_le_univ S)
  omega

private theorem decrease_of_rank (hs : Sync M) (hr : 2 ≤ r) (rank : (states M v).card = r)
    (h : Independent M r t S) (hv : v.length ≤ a) (ha : a ≤ t) :
    Module.finrank ℚ (V M r t) + (t-a) ≤ Module.finrank ℚ (V M r a) := by
  apply decrease M h ha
  intro i hi hiS eq
  obtain ⟨w, q, reset⟩ := hs
  exact no_single M hr rank q (antitone M (hv.trans hi) (single_of_eq M (by omega) hiS eq reset))

/-- Given a rank-r word, the dimension drop can be bounded without assuming strong connectivity. -/
theorem dim_le_of_rank (hs : Sync M) (hr : 2 ≤ r) (rank : (states M v).card = r)
    (h : Independent M r t S) (ha : v.length ≤ t) :
    Module.finrank ℚ (V M r t) + (t-v.length) ≤ Fintype.card Q - r + 1 :=
  (decrease_of_rank M hs hr rank h le_rfl ha).trans (dim_at_rank M (by omega) rank (h.mono ha))

/-- If an independent set survives until time |v|+n−r, the dimension drops by exactly 1 at every step from time |v|. -/
theorem dim_eq_of_rank (hs : Sync M) (hr : 2 ≤ r) (rank : (states M v).card = r)
    (h : Independent M r t S) (len : v.length + (Fintype.card Q - r) ≤ t)
    (hv : v.length ≤ a) (ha : a ≤ t) :
    Module.finrank ℚ (V M r a) = t - a + 1 := by
  have pos : 1 ≤ Module.finrank ℚ (V M r t) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    exact row_ne_zero (show 0 < S.card by rw [h.card]; omega)
      (Submodule.mem_bot ℚ |>.mp (eq ▸ h.mem))
  have lower := decrease_of_rank M hs hr rank h hv ha
  have upper := dim_le_of_rank M hs hr rank (h.mono ha) hv
  omega

/-- At most one r-element independent set survives until time |v|+n−r. -/
theorem unique_of_rank (hs : Sync M) (hr : 2 ≤ r) (rank : (states M v).card = r)
    (hS : Independent M r t S) (hT : Independent M r t T)
    (len : v.length + (Fintype.card Q - r) ≤ t) : S = T := by
  have d := dim_eq_of_rank M hs hr rank hS len (by omega : v.length ≤ t) le_rfl
  have ne := row_ne_zero (show 0 < S.card by rw [hS.card]; omega)
  have eq : Submodule.span ℚ {row S} = V M r t := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hS.mem)
    · rw [finrank_span_singleton ne]
      omega
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ hT.mem :
    row T ∈ Submodule.span ℚ {row S})
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (hS.card.trans hT.card.symm).le
  intro x hx
  by_contra miss
  simpa [row_apply, hx, miss] using congrFun hc x

end CernyIndependentSpan
