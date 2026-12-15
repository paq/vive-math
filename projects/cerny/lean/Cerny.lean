module

public import Cerny.Extension
public import Cerny.Five
public import Cerny.Cuts
public import Cerny.Detour
public import Cerny.Cubic
public import Cerny.Sperner
public import Cerny.Shuttle
public import Cerny.IndependentSpan
public import Cerny.PeriodicGap
public import Cerny.MassExamples
public import Cerny.Layers
public import Cerny.TwoLayerCycle
public import Cerny.Barrier
public import Cerny.BlockCeiling
public import Cerny.BlockRate
public import Cerny.ContactOptimum
public import Cerny.ContactStability
public import Cerny.Cross
public import Cerny.DelayDomains
public import Cerny.DepthRate
public import Cerny.Front
public import Cerny.HalfPrice
public import Cerny.JointTail

/-!
# Matching Concrete Examples with General Families

Relabel the states and verify the actions of both letters across all states.
Synchronizing word membership does not depend on the initial state or accepting set.
This root module also re-exports all formalized Cerny conjecture modules.
-/

@[expose] public section

namespace CernyBridge.Standard
open Sum

def Matches {n m k : ℕ} (M : DFA Bool (Fin n)) (f : Fin n → ZMod m ⊕ Fin k) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    ∀ x b, f (M.step x b) = (machine m k).step (f x) b

theorem four₁ : Matches (m := 4) (k := 0) CernyFour.M₁
    ![inl 0, inl 1, inl 2, inl 3] := by unfold Matches; decide

theorem four₂ : Matches (m := 3) (k := 1) CernyFour.M₂
    ![inl 0, inl 1, inr 0, inl 2] := by unfold Matches; decide

theorem five : Matches (m := 3) (k := 2) CernyFive.M
    ![inl 0, inl 1, inl 2, inr 0, inr 1] := by unfold Matches; decide

end CernyBridge.Standard
