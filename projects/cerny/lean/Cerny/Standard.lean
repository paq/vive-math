module

public import Cerny.Circle
public import Cerny.Weighted

/-!
# A family simultaneously extending the two 4-state examples

A rotates an m-point cycle and fixes k outer points.
B merges 0 and −1 on the cycle and sends them through the k outer points in order back to 0.
-/

@[expose] public section

namespace CernyBridge.Standard

open Sum

def A {m k : ℕ} : ZMod m ⊕ Fin k → ZMod m ⊕ Fin k
  | inl x => inl (x + 1)
  | inr z => inr z

def B {m k : ℕ} : ZMod m ⊕ Fin k → ZMod m ⊕ Fin k
  | inl x =>
    if x = 0 ∨ x = -1 then
      if h : 0 < k then inr ⟨0, h⟩ else inl 0
    else inl x
  | inr z => if h : z.val + 1 < k then inr ⟨z.val + 1, h⟩ else inl 0

def machine (m k : ℕ) : DFA Bool (ZMod m ⊕ Fin k) where
  step q b := if b then B q else A q
  start := inl 0
  accept := ∅

/-- The letter in a general Chain that does not permute indices on either the cycle or the chain. -/
def letter {m : ℕ} (k : ℕ) (hne : (0 : ZMod m) ≠ -1) : Chain (ZMod m) k :=
  ⟨0, -1, hne, Equiv.refl _, Equiv.refl _⟩

theorem letter_act {m k : ℕ} [NeZero k] (hne : (0 : ZMod m) ≠ -1)
    (q : ZMod m ⊕ Fin k) : (letter k hne).act q = B q := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    cases q with
    | inl x => simp [B, Chain.act, Chain.D, letter]
    | inr z =>
      change (if z = (Fin.last k) then inl (0 : ZMod m) else inr (z+1)) = B (inr z)
      by_cases hz : z = Fin.last k
      · simp [hz, B]
      · have hl : z < Fin.last k := lt_of_le_of_ne (Fin.le_last z) hz
        have hi : z.val + 1 < k + 1 := by simp [Fin.lt_def] at hl; omega
        rw [ite_eq_right hz, B, dite_eq_left hi]
        exact congrArg Sum.inr (Fin.ext (Fin.val_add_one_of_lt hl))

theorem generates (m : ℕ) [NeZero m] :
    Generates (fun _ : Unit => (0 : ZMod m)) (fun _ => -1) := by
  let H := AddSubgroup.closure (Set.range fun _ : Unit => (-1 : ZMod m) - 0)
  have h : (-1 : ZMod m) - 0 ∈ H := AddSubgroup.subset_closure ⟨(), rfl⟩
  have one : (1 : ZMod m) ∈ H := by simpa using H.neg_mem h
  apply H.eq_top_iff'.mpr
  intro x
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using H.nsmul_mem one x.val

/-- Relabeling states and letters preserves synchronizing word lengths whenever transitions match. -/
private theorem transport {σ τ : Type} (M : DFA (Option Unit) σ) (N : DFA Bool τ)
    (f : σ → τ) (hf : Function.Surjective f)
    (hs : ∀ q c, f (M.step q c) = N.step (f q) c.isSome) {l : ℕ}
    (h : ∃ w : List (Option Unit), (∃ p, ∀ q, M.evalFrom q w = p) ∧ w.length ≤ l) :
    ∃ w : List Bool, (∃ p, ∀ q, N.evalFrom q w = p) ∧ w.length ≤ l := by
  have run (w : List (Option Unit)) (q : σ) :
      f (M.evalFrom q w) = N.evalFrom (f q) (w.map Option.isSome) := by
    induction w generalizing q with
    | nil => rfl
    | cons c w ih => rw [List.map_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, ih, hs]
  obtain ⟨w, ⟨p, hp⟩, hl⟩ := h
  refine ⟨w.map Option.isSome, ⟨f p, fun q => ?_⟩, by simpa using hl⟩
  obtain ⟨x, rfl⟩ := hf q
  rw [← run, hp]

theorem short_reset (m k : ℕ) (hm : 3 ≤ m) :
    ∃ w : List Bool, (∃ p, ∀ q, (machine m k).evalFrom q w = p) ∧
      w.length ≤ (m + k - 1)^2 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hne : (0 : ZMod m) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  cases k with
  | zero =>
    have h := Circle.short_reset (fun _ : Unit => (0 : ZMod m)) (fun _ => -1)
      (fun _ => Equiv.refl _) hm (fun _ => hne) (generates m)
    refine transport _ (machine m 0) inl ?_ ?_ h
    · rintro (q | z)
      · exact ⟨q, rfl⟩
      · exact Fin.elim0 z
    · intro q c
      cases c with
      | none => rfl
      | some b =>
        by_cases hq : q = 0 <;> simp [machine, B, Circle.machine, hq, hne]
        by_cases hr : q = -1 <;> simp [hr]
  | succ k =>
    have h := CernyBridge.short_reset (Equiv.refl _) (fun _ : Unit => letter (k+1) hne)
      hm (generates m)
    refine transport _ _ id Function.surjective_id ?_ h
    intro q c
    cases c with
    | none => cases q <;> rfl
    | some b => exact letter_act hne q

end CernyBridge.Standard
