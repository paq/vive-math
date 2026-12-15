module

public import Cerny.PairSpread
import Mathlib.Algebra.BigOperators.Field

/-!
# Average Weight Avoiding Two Vertices Simultaneously

Suppose vertices b, c have small overlap, and let A be the per-sample average.
Since row averages of overlap are nearly equal across vertices, the average weight
avoiding both b and c barely exceeds the average of A−2A², bounded via its tangent line.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyOscillation
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G E H : V → Finset V} {r δ γ a t R p z : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}


theorem Flow.scale (f : Flow M R) (F : V → ℚ) :
    R * ∑ x, F x = 10^12 * avg F := by
  have pos : (0:ℚ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨M.start⟩)
  have eq := f.total
  rw [mass,card_univ] at eq
  rw [avg,← eq,mul_assoc,mul_div_cancel₀ _ pos.ne']

omit [DecidableEq V] [Nonempty I] in
theorem switch_avg (F : I → V → ℚ) :
    avg (fun i => avg (F i)) = avg (fun x => avg (fun i => F i x)) := by
  unfold avg
  rw [← sum_div,← sum_div,div_right_comm,sum_comm]

omit [DecidableEq V] in
theorem Pattern.bounded (h : Pattern M G r δ γ S u E) (x y : V) :
    0 ≤ overlap u x y ∧ overlap u x y ≤ 1 := by
  refine ⟨?_,avg_upper (fun i => ?_)⟩
  · rw [← avg_const I 0]
    exact avg_mono fun i => mul_nonneg (h.unit i x).1 (h.unit i y).1
  · exact (mul_le_of_le_one_left (h.unit i y).1 (h.unit i x).2).trans (h.unit i y).2

theorem Pattern.rows (h : Pattern M G r δ γ S u E) (f : Flow M R)
    (small : δ ≤ 1/10^80) (x y : V) :
    avg (overlap u y) ≤ avg (overlap u x) + 1/10^60 := by
  have : Nonempty V := ⟨M.start⟩
  obtain ⟨z,rfl⟩ := f.one x y
  let A := (univ : Finset V).image (fun v => M.step v z)
  have lost : mass R (univ : Finset V) ≤ mass R A + 1/10^65 := by
    simpa only [DFA.evalFrom_singleton] using f.keep [z] (by simp) (univ : Finset V)
  have miss : R * ∑ v ∈ Aᶜ, overlap u (M.step x z) v ≤ 1/10^65 := by
    have cmp := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := Aᶜ) (fun v _ => (h.bounded (M.step x z) v).2)) f.pos.le
    have cnt : mass R A + mass R Aᶜ = mass R (univ : Finset V) := by
      rw [mass,mass,mass,← mul_add,← Nat.cast_add,card_add_card_compl,card_univ]
    rw [sum_const,nsmul_eq_mul,mul_one] at cmp
    unfold mass at cnt lost
    linarith only [cnt,lost,cmp]
  have img : ∑ v ∈ A, overlap u (M.step x z) v ≤
      ∑ v, overlap u (M.step x z) (M.step v z) :=
    sum_image_le_of_nonneg (fun _ _ => (h.bounded _ _).1)
  have pass := avg_le_add (f := fun v => overlap u (M.step x z) (M.step v z))
    (g := overlap u x) (a := 1/10^80) (fun v => by
      linarith only [(abs_le.mp (h.move z x v)).1,small])
  have full := congrArg (fun w : ℚ => R*w) (sum_add_sum_compl A (overlap u (M.step x z)))
  rw [mul_add,f.scale] at full
  have ok := mul_le_mul_of_nonneg_left img f.pos.le
  rw [f.scale] at ok
  linarith only [full,miss,ok,pass]

theorem Pattern.second_moment (h : Pattern M G r δ γ S u E) (f : Flow M R)
    (small : δ ≤ 1/10^80) (x : V) :
    avg (fun i => avg (u i) * avg (u i)) ≤ avg (overlap u x) + 1/10^60 := by
  have : Nonempty V := ⟨M.start⟩
  have all := avg_upper fun y => h.rows f small x y
  unfold overlap at all
  have eq (y : V) : avg (fun v => avg (fun i => u i y * u i v)) =
      avg (fun i => u i y * avg (u i)) := by
    rw [switch_avg (fun v i => u i y * u i v)]
    simp only [avg_mul_left]
  simp_rw [eq] at all
  rw [switch_avg (fun y i => u i y * avg (u i))] at all
  simp only [avg_mul_right] at all
  unfold overlap
  rw [eq]
  exact all

def mask (u : I → V → ℚ) (b c : V) (i : I) := (1-u i b)*(1-u i c)

def shade (u : I → V → ℚ) (b c x : V) := avg fun i => mask u b c i * u i x

omit [DecidableEq V] [Nonempty I] in
theorem Pattern.unit_mask (h : Pattern M G r δ γ S u E) (b c : V) (i : I) :
    0 ≤ mask u b c i ∧ mask u b c i ≤ 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr (h.unit i b).2) (sub_nonneg.mpr (h.unit i c).2),
    (mul_le_of_le_one_left (sub_nonneg.mpr (h.unit i c).2)
      (sub_le_self _ (h.unit i b).1)).trans (sub_le_self _ (h.unit i c).1)⟩

omit [DecidableEq V] in
theorem Pattern.shade_bounds (h : Pattern M G r δ γ S u E) (b c x : V) :
    0 ≤ shade u b c x ∧ overlap u x x ≤ shade u b c x + overlap u b x + overlap u c x := by
  constructor
  · rw [← avg_const I 0]
    exact avg_mono fun i => mul_nonneg (h.unit_mask b c i).1 (h.unit i x).1
  unfold shade overlap
  rw [← avg_add,← avg_add]
  apply avg_mono
  intro i
  unfold mask
  linarith only [mul_nonneg (h.unit i x).1 (sub_nonneg.mpr (h.unit i x).2),
    mul_nonneg (mul_nonneg (h.unit i b).1 (h.unit i c).1) (h.unit i x).1]

theorem Pattern.shade_limit (h : Pattern M G r δ γ S u E) (f : Flow M R)
    (small : δ ≤ 1/10^80) (low : ∀ v, a ≤ overlap u v v) (big : 1/4 ≤ a)
    (b c : V) (bc : overlap u b c ≤ 1/10^11) :
    avg (shade u b c) ≤ a*(1-2*a)+1/10^10 := by
  have : Nonempty V := ⟨M.start⟩
  have mean (v : V) : a ≤ avg (fun i => u i v) :=
    (low v).trans (avg_mono (fun i => mul_le_of_le_one_left (h.unit i v).1 (h.unit i v).2))
  have ma := avg_mono (f := fun _ : V => a) mean
  rw [avg_const,switch_avg (fun v i => u i v)] at ma
  have second := avg_mono fun i => show
      2*a*avg (u i) ≤ avg (u i)*avg (u i) + a^2 by linarith only [sq_nonneg (avg (u i)-a)]
  rw [avg_mul_left, avg_add, avg_const] at second
  have each (v : V) : shade u b c v + overlap u b v + overlap u c v ≤
      avg (fun i => u i v) + overlap u b c := by
    unfold shade overlap
    rw [← avg_add,← avg_add,← avg_add]
    apply avg_mono
    intro i
    unfold mask
    linarith only [mul_nonneg (mul_nonneg (h.unit i b).1 (h.unit i c).1)
      (sub_nonneg.mpr (h.unit i v).2)]
  have linear := avg_mono each
  rw [avg_add,avg_add,avg_add,avg_const,switch_avg (fun v i => u i v)] at linear
  linarith only [linear,second,h.second_moment f small b,h.second_moment f small c,bc,
    mul_nonneg (show 0 ≤ 4*a-1 by linarith only [big]) (sub_nonneg.mpr ma)]

end CernyPairCover
