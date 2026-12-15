module

public import Cerny.Reduction
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Weights carried on word preimages

Assign nonnegative weights to states; after reading a word, each state's weight is the sum
over its preimage. The payoff 4t/(1+t) − t attains its maximum value 1 at t = 1.
The deviation from the tangent can be expressed using the squared difference between
the weight at the tangency point and the new weight.
-/

@[expose] public section

namespace CernyProfile

open Finset CernyReturn CernyRanks
open scoped Classical
noncomputable section

variable {α Q : Type*} [Fintype Q] (M : DFA α Q)

def fiber (w : List α) (q : Q) : Finset Q :=
  univ.filter fun z => M.evalFrom z w = q

def push (w : List α) (x : Q → ℝ) (q : Q) : ℝ := ∑ z ∈ fiber M w q, x z

theorem mem_fiber {q z : Q} {w : List α} : z ∈ fiber M w q ↔ M.evalFrom z w = q := by
  simp [fiber]

theorem push_nonneg (w : List α) {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q) (q : Q) :
    0 ≤ push M w x q :=
  sum_nonneg fun i _ => hx i

theorem push_ge (w : List α) {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q) (q : Q) :
    x q ≤ push M w x (M.evalFrom q w) :=
  single_le_sum (fun i _ => hx i) ((mem_fiber M).mpr rfl)

theorem push_nil (x : Q → ℝ) : push M [] x = x := by
  funext q
  have h : fiber M [] q = {q} := by ext z; simp [mem_fiber]
  rw [push, h, sum_singleton]

theorem sum_push (w : List α) (x : Q → ℝ) : ∑ q, push M w x q = ∑ q, x q := by
  exact sum_fiberwise _ (fun q => M.evalFrom q w) x

theorem pair_push (w : List α) (x f : Q → ℝ) :
    ∑ q, push M w x q * f q = ∑ q, x q * f (M.evalFrom q w) := by
  rw [← sum_fiberwise univ (fun q => M.evalFrom q w) (fun q => x q * f (M.evalFrom q w))]
  apply sum_congr rfl
  intro y _
  rw [push, sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [(mem_filter.mp hq).2]

theorem push_append (u v : List α) (x : Q → ℝ) :
    push M (u ++ v) x = push M v (push M u x) := by
  funext q
  have h := pair_push M u x (fun z => if M.evalFrom z v = q then 1 else 0)
  simpa [push, fiber, sum_filter, DFA.evalFrom_of_append] using h.symm

theorem push_mix (w : List α) (x y : Q → ℝ) (t : ℝ) (q : Q) :
    push M w (fun z => x z + t * (y z - x z)) q =
      push M w x q + t * (push M w y q - push M w x q) := by
  simp only [push, sum_add_distrib, ← mul_sum, sum_sub_distrib]

theorem push_sub (w : List α) (x y : Q → ℝ) (q : Q) :
    push M w (fun z => y z - x z) q = push M w y q - push M w x q := by
  simp only [push, sum_sub_distrib]

/-- Even for an infinite alphabet, picking one shortest representative per word action yields finitely many words. -/
theorem representatives :
    ∃ W : Finset (List α), W.Nonempty ∧
      ∀ u, ∃ v ∈ W, v.length ≤ u.length ∧ ∀ q, M.evalFrom q v = M.evalFrom q u := by
  let act (w : List α) := fun q => M.evalFrom q w
  let R := Set.range act
  have short (f : R) : ∃ v, act v = f.val ∧ ∀ u, act u = f.val → v.length ≤ u.length := by
    have e : ∃ k, ∃ v, act v = f.val ∧ v.length = k := by
      obtain ⟨v, hv⟩ := f.property
      exact ⟨_, v, hv, rfl⟩
    obtain ⟨v, hv, he⟩ := Nat.find_spec e
    exact ⟨v, hv, fun u hu => he.le.trans (Nat.find_min' e ⟨_, hu, rfl⟩)⟩
  choose rep hr hs using short
  let _ := (Set.toFinite R).fintype
  let _ : Nonempty R := ⟨⟨act [], [], rfl⟩⟩
  refine ⟨univ.image rep, univ_nonempty.image _, fun u => ?_⟩
  let f : R := ⟨act u, u, rfl⟩
  exact ⟨_, mem_image_of_mem rep (mem_univ f), hs f u rfl, congrFun (hr f)⟩

def gain (t : ℝ) := 4*t / (1+t) - t

def slope (b : ℝ) := 4 / (1+b)^2 - 1

def gap (b t : ℝ) := 4 * (t-b)^2 / ((1+t)*(1+b)^2)

lemma gap_nonneg {b t : ℝ} (ht : 0 ≤ t) : 0 ≤ gap b t := by
  unfold gap
  positivity

lemma gain_sub {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    gain t - gain b = (t-b) * (4 / ((1+b)*(1+t)) - 1) := by
  have bp : 0 < 1 + b := by linarith
  have tp : 0 < 1 + t := by linarith
  unfold gain
  field_simp
  ring

lemma tangent {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    gain t - gain b = (t-b) * slope b - gap b t := by
  have bp : 0 < 1 + b := by linarith
  have tp : 0 < 1 + t := by linarith
  unfold gain slope gap
  field_simp
  ring

lemma gain_caps {t : ℝ} (ht : 0 ≤ t) : gain t ≤ 3*t ∧ gain t ≤ 4-t := by
  unfold gain
  constructor
  · have h : 4*t/(1+t) ≤ 4*t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  · have h : 4*t/(1+t) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

def payoff (a : ℝ) (w : List α) (x : Q → ℝ) :=
  (∑ q, gain (push M w x q)) + a * w.length

theorem payoff_bounds {x : Q → ℝ} (hx : ∀ q, 0 ≤ x q) (a : ℝ) :
    payoff M a [] x ≤ 3 * ∑ q, x q ∧
      payoff M a [] x ≤ 4 * (Fintype.card Q : ℝ) - ∑ q, x q := by
  simp only [payoff, push_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun q _ => (gain_caps (hx q)).1
  · refine (sum_le_sum (s := univ) (fun q _ => (gain_caps (hx q)).2)).trans ?_
    simp [sum_sub_distrib, mul_comm]

/-- Dual conditions satisfied by state weights and a probability distribution on a finite set of words.
The final inequality bounds the change in payoff when prepending the same word u to every word. -/
structure Dual (a : ℝ) (x : Q → ℝ) (W : Finset (List α)) (p : List α → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ x q
  small : ∑ q, x q ≤ 4 * (Fintype.card Q : ℝ)
  prob : ∀ w ∈ W, 0 ≤ p w
  total : ∑ w ∈ W, p w = 1
  unit : ∀ q, ∑ w ∈ W, p w * slope (push M w x (M.evalFrom q w)) ≤ 0
  tight : ∑ w ∈ W, p w * (∑ q, push M w x q * slope (push M w x q)) = 0
  budget : ∀ u : List α,
    (∑ w ∈ W, p w * (∑ q, gap (push M w x q) (push M w (push M u x) q))) -
      (∑ w ∈ W, p w * (∑ q, push M u x q * slope (push M w x (M.evalFrom q w)))) ≤
        a * u.length

end

end CernyProfile
