module

public import Cerny.Atoms
public import Cerny.Packing
public import Cerny.Return

/-!
# Expansion of Graphs Nearly Preserved by Short Words

Consider a synchronizing automaton in which every vertex can reach every vertex in 1 letter.
Assume that short words shrink sets only slightly and enlarge neighborhoods in the image only slightly.
Two sets with no edges between them satisfy a size constraint determined by the minimum degree.
-/

@[expose] public section

namespace CernyExpansion
open Finset

variable {α V : Type*} [DecidableEq V] [Fintype V]
variable {G : V → Finset V} {r d e : ℚ} {K : ℕ} {A B : Finset V} {M : DFA α V}

/-- Hypotheses on short words, including the empty word. -/
def Preserves (M : DFA α V) (G : V → Finset V) (r e : ℚ) (K : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ 2*K+1 → Nearly G r e (fun x => M.evalFrom x w)

omit [DecidableEq V] in
theorem Bounds.unit (h : Bounds G r K d e) {U : Finset V}
    (le : Fintype.card V ≤ U.card * K^2) : 1 ≤ mass r U := by
  have hk : 0 < (K : ℚ) := by linarith only [h.large]
  have he := h.total
  rw [mass, card_univ] at he
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr le) h.pos.le
  push_cast at hu
  apply (mul_le_mul_iff_right₀ (show 0 < (K : ℚ)^2 by positivity)).mp
  unfold mass
  linarith only [he, hu]

omit [DecidableEq V] in
private theorem small_card (h : Bounds G r K d e) {U : Finset V} (le : mass r U ≤ 1) :
    U.card * K ≤ Fintype.card V := by
  have he := h.total
  rw [mass, card_univ] at he
  suffices (U.card : ℚ) * K ≤ Fintype.card V by exact_mod_cast this
  apply (mul_le_mul_iff_right₀ h.pos).mp
  have hk : 0 < (K : ℚ) := by linarith only [h.large]
  unfold mass at le
  nlinarith only [he, h.large, mul_le_mul_of_nonneg_right le hk.le,
    mul_le_mul_of_nonneg_right h.large hk.le]

private theorem family (h : Bounds G r K d e) (P : Pair G r K d A B)
    (approx : Preserves M G r e K) :
    CernyPacking.Family K (fun w => A.image fun x => M.evalFrom x w) := by
  have he := h.total
  rw [mass, card_univ] at he
  have hk : 0 < (K : ℚ) := by linarith only [h.large]
  constructor
  · intro w hw
    let U := A.image fun x => M.evalFrom x w
    have big : 5 * (K : ℚ) ≤ mass r U := (h.both_large P (approx w hw)).1
    suffices 5 * (Fintype.card V : ℚ) ≤ (K : ℚ) * U.card by exact_mod_cast this
    apply (mul_le_mul_iff_right₀ h.pos).mp
    unfold mass at big
    linarith only [he, mul_le_mul_of_nonneg_right big hk.le]
  · intro u v hu hv
    refine or_iff_not_imp_left.mpr fun hl => ?_
    have high := h.unit (not_lt.mp hl)
    rw [inter_comm] at high
    exact ⟨small_card h (h.close_pair P (approx u hu) (approx v hv)
      (by rwa [inter_comm])).1, small_card h (h.close_pair P (approx v hv) (approx u hu) high).1⟩
  · intro u v _ _ a
    let f (x : V) := M.step x a
    let U := A.image fun x => M.evalFrom x u
    let W := A.image fun x => M.evalFrom x v
    have loss : ∀ S : Finset V, mass r S ≤ mass r (S.image f) + e :=
      (approx [a] (by simp)).loss
    have bound := mass_image_inter h.pos.le f loss U W
    suffices (U.image f ∩ W.image f).card * K ≤ (U ∩ W).card * K + Fintype.card V by
      simpa only [U, W, f, image_image, Function.comp_def, DFA.evalFrom_append_singleton] using this
    suffices ((U.image f ∩ W.image f).card : ℚ) * K ≤
        ((U ∩ W).card : ℚ) * K + (Fintype.card V : ℚ) by exact_mod_cast this
    apply (mul_le_mul_iff_right₀ h.pos).mp
    unfold mass at bound
    have be : e ≤ (K : ℚ) := by linarith only [h.small, h.large]
    linarith only [he, mul_le_mul_of_nonneg_right be hk.le,
      mul_le_mul_of_nonneg_right bound hk.le]

/-- Upper bound on the sum of sizes of two sets with no edges between them; the two sets may coincide. -/
theorem expansion (h : Bounds G r K d e) (approx : Preserves M G r e K)
    (one : ∀ x y, ∃ a, M.step x a = y) (sync : CernyReturn.Sync M)
    {S T : Finset V} (hs : 1 ≤ mass r S) (ht : 1 ≤ mass r T) (empty : links r G S T = 0) :
    mass r S + mass r T + d ≤ (K : ℚ)^2 + 20*K := by
  by_contra! big
  obtain ⟨A, B, p⟩ := h.extremal hs ht empty big
  have hr := h.pos
  have hk : 10 ≤ K := by exact_mod_cast h.large
  have fam := family h p approx
  have ha : 1 ≤ mass r A := by linarith only [p.size, h.large]
  have ne : A.Nonempty := by
    by_contra! hn
    simp [hn, mass] at ha
    exact (not_le.mpr zero_lt_one) ha
  obtain ⟨x, _, hx⟩ : ∃ x ∈ A, mass r (G x ∩ B) ≤ 1 := by
    apply exists_le_of_sum_le ne
    apply (mul_le_mul_iff_right₀ hr).mp
    simpa only [links, sum_const, nsmul_eq_mul, mul_one, mass] using p.sparse.trans ha
  -- Transport the small degree at x to all vertices using the class of the empty word.
  have all (y : V) : mass r (G y ∩ B) ≤ 3 := by
    obtain ⟨w, hw, ew, large⟩ := CernyPacking.short_return hk fam one sync x y
    have nw := approx w (by omega)
    have close := (h.close_pair p (approx [] (by simp)) nw (h.unit large)).2
    let U := B.image fun q => M.evalFrom q w
    have loss : mass r (B \ U) ≤ 1 := by simpa [U] using close
    have move : mass r (G y ∩ U) ≤ mass r (G x ∩ B) + e := by
      rw [← ew]
      exact nw.row x B
    have sub : G y ∩ B ⊆ (G y ∩ U) ∪ (B \ U) := by
      intro z hz
      obtain ⟨hy, hb⟩ := mem_inter.mp hz
      by_cases hu : z ∈ U
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, hu⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hu⟩)
    linarith only [h.small, hx, move, loss, mass_mono hr.le sub,
      mass_union r (G y ∩ U) (B \ U), mass_nonneg hr.le ((G y ∩ U) ∩ (B \ U))]
  have up := links_upper (G := G) hr.le univ B (fun y _ => all y)
  rw [links_flip h.sym, h.total] at up
  have low := links_lower (G := G) (d := d) hr.le B univ
    (fun x _ => by simpa using h.degree x)
  have hb := p.size.trans p.orient
  have hp : 0 < (K : ℚ) := by linarith only [h.large]
  linarith only [up, low, mul_le_mul hb h.dense (by positivity) (mass_nonneg hr.le _),
    show 0 < (K : ℚ)^2 by positivity]

end CernyExpansion
