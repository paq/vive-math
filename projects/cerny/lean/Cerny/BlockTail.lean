module

public import Cerny.BlockLaw

/-!
# Separating Preimage Detection from Mean Correction

Fix the distribution of the left word first. Even after concatenating an independent word
on the right, the probability that the preimage size changes remains at least 1/n for every
proper nonempty subset. Mean correction depends only on the expected incoming count at each state.
-/

@[expose] public section

namespace CernyBlockTail

open Finset CernyRanks CernyReturn CernyProfile CernyOverlay CernyBlockDrift
open CernyRandomBlocks CernyFixedReduction CernyBlockLaw
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {U V P : Mix α}
local notation "n" => Fintype.card Q

/-- Choose the left word from U and the right word from V independently, then concatenate them. -/
def Joint (U V P : Mix α) := ∀ f : List α → ℝ,
  P.mean f = V.mean (fun v => U.mean fun u => f (u++v))

theorem append (U V : Mix α) : ∃ P, Joint U V P := by
  let I := V.words ×ˢ U.words
  let w (i : List α × List α) := i.2 ++ i.1
  let p (i : List α × List α) := V.p i.1 * U.p i.2
  let r (z : List α) := ∑ i ∈ I with w i = z, p i
  have law (f : List α → ℝ) :
      ∑ z ∈ I.image w, r z * f z = V.mean fun v => U.mean fun u => f (u++v) := by
    have maps : ∀ i ∈ I, w i ∈ I.image w := fun i h => mem_image_of_mem _ h
    have pair : ∑ i ∈ I, p i * f (w i) = V.mean fun v => U.mean fun u => f (u++v) := by
      simp [I,w,p,Mix.mean,sum_product,mul_sum,mul_assoc]
    rw [← pair, ← sum_fiberwise_of_maps_to maps (fun i => p i * f (w i))]
    refine sum_congr rfl fun z _ => ?_
    unfold r
    rw [sum_mul]
    exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]
  have mass : ∑ z ∈ I.image w, r z = 1 := by
    simpa [Mix.const] using law (fun _ => 1)
  refine ⟨⟨I.image w,r,?_,mass⟩,law⟩
  intro z _
  refine sum_nonneg fun i h => ?_
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
  exact mul_nonneg (V.pos _ a) (U.pos _ b)

theorem Joint.time (h : Joint U V P) : P.length = U.length + V.length := by
  unfold Mix.length
  rw [h]
  simp only [List.length_append,Nat.cast_add,Mix.add,Mix.const]

omit [DecidableEq Q] in
theorem Joint.transport (h : Joint U V P) (M : DFA α Q) (q : Q) :
    incoming M P q = V.mean (fun v => push M v (incoming M U) q) := by
  have counts (u : List α) (y : Q) : (size M u y:ℝ) = push M u (fun _ => 1) y := by
    simp [size,push]
  unfold incoming
  rw [h]
  simp only [counts,push_append]
  apply congrArg V.mean
  funext v
  exact (Mix.sum U (fiber M v q) (fun y u => push M u (fun _ => 1) y)).symm

def Probe (M : DFA α Q) (U : Mix α) :=
  ∀ (B : Finset Q) (r : ℕ), 0 < r → r < n → 1/(n:ℝ) ≤ U.mean fun u =>
    if (CernyTrace.pre M univ B u).card ≠ r then 1 else 0

theorem probes (hs : Sync M) (sc : Strong α Q M) :
    ∃ U : Mix α, U.words.card ≤ n ∧ CernyRandomBlocks.Short U (n-1) ∧ Probe M U := by
  obtain ⟨U,a,b,d⟩ := CernyBlockBasis.arbitrary hs sc
    (show (univ : Finset Q).Nonempty from ⟨M.start,mem_univ _⟩)
  rw [card_univ] at d
  exact ⟨U,a,b,d⟩

theorem Probe.detect (p : Probe M U) (j : Joint U V P) (h : ℕ) :
    Detects M h P := by
  rintro B non ⟨q,out⟩ _
  have top : B.card < n := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun sub => out (sub (mem_univ _))⟩
  rw [j]
  refine (V.const _).symm.le.trans (V.mono ?_)
  intro v
  have pre (u : List α) : CernyTrace.pre M univ B (u++v) =
      CernyTrace.pre M univ (CernyTrace.pre M univ B v) u := by
    ext x
    simp [CernyTrace.pre,DFA.evalFrom_of_append]
  simpa only [pre] using! p (CernyTrace.pre M univ B v) B.card (card_pos.mpr non) top

/-- The correcting distribution V is only required to map a single vector in expectation. -/
theorem correct (p : Probe M U) (V : Mix α)
    (ok : ∀ q, V.mean (fun v => push M v (incoming M U) q) = 1) :
    ∃ P : Mix α, P.length = U.length + V.length ∧ Balanced M P ∧ Detects M n P := by
  obtain ⟨P,j⟩ := append U V
  exact ⟨P,j.time,fun q => (j.transport M q).trans (ok q),p.detect j n⟩

end CernyBlockTail
