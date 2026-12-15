module

public import Cerny.Pollard
public import Cerny.Oscillation
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Field

/-!
# Vertex Coverage Fraction of Short-Word Images of an Independent Set

At vertices of an independent set A, removing A from the neighborhood loses no mass.
Meanwhile, the number of vertices with small loss overall is bounded via a Pollard-type inequality.
Both estimates are applied to a word family whose neighborhood power means are nearly constant.
-/

@[expose] public section

namespace CernyCoverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation

variable {α I V : Type*} [DecidableEq V] [Fintype V] [Fintype I]
variable {M : DFA α V} {G : V → Finset V} {r p e η a q : ℚ} {k K J : ℕ}

def incidence (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0

def frequency (A : I → Finset V) (x : V) := avg (fun i => incidence (A i) x)

theorem integral_incidence (r : ℚ) (A : Finset V) :
    r * ∑ x, incidence A x = mass r A := by
  simp [incidence,mass,sum_ite_mem]

theorem integral_frequency (r : ℚ) (A : I → Finset V) :
    r * ∑ x, frequency A x = avg (fun i => mass r (A i)) := by
  unfold frequency
  rw [← avg_sum (fun i x => incidence (A i) x),← avg_mul_left]
  simp_rw [integral_incidence]

def test (r : ℚ) (G : V → Finset V) (k : ℕ) (B : Finset V) (x : V) :=
  mass r (G x \ B) ^ k

end CernyCoverage
