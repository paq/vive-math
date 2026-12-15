module

public import Cerny.Exceptions
public import Cerny.MomentScale
public import Cerny.Resolution
public import Cerny.Greedy

/-!
# Setup for Uniform Covers of Independent Sets

Fix error tolerances and degree lower bounds first. This determines a single threshold on
precision J independent of state count and alphabet size.
-/

@[expose] public section

namespace CernyOnset

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion CernySparseCover
open scoped Classical

def precision : ℕ := 10^18
def lower : ℚ := 1/(precision:ℚ)
def error : ℚ := 1/10^80
def pairError : ℚ := 1/10^12

structure Ready (J : ℕ) : Prop where
  fine : precision ≤ J
  long : CernyFibreTime.horizon precision ≤ J
  moments : CernyPositivePart.Scale J
  band : ∀ F : ℚ → ℚ, Monotone F → (∀ x, 0 ≤ F x) → F 1 ≤ 1 →
    ∃ τ η : ℚ, ∃ k : ℕ, Scale lower error τ η k J ∧ F (2*τ) ≤ F (τ^4) + error

theorem sufficient : ∃ J₀ : ℕ, ∀ J ≥ J₀, Ready J := by
  obtain ⟨J₁,b⟩ := select (δ := error) (κ := lower)
    (by unfold error; positivity) (by norm_num [error]) (by norm_num [lower,precision])
    (by norm_num [lower,precision])
  obtain ⟨J₂,q⟩ := CernyPositivePart.scale
  refine ⟨max precision (max (CernyFibreTime.horizon precision) (max J₁ J₂)),?_⟩
  intro J h
  obtain ⟨p,m⟩ := max_le_iff.mp h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp m
  obtain ⟨u,v⟩ := max_le_iff.mp h₂
  exact ⟨p,h₁,q J v,b J u⟩

variable {J : ℕ}

theorem Ready.scale (f : Ready J) : 100 ≤ J := (by decide : 100 ≤ precision).trans f.fine

theorem Ready.tiny (f : Ready J) : 1/(J:ℚ) ≤ 1/10^18 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast f.fine)

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g z : List α}
variable {L s t u d : ℕ}

theorem covered (c : Ready J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(resolution J)+2) (divisions (resolution J)) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (cal : Calm M ι v (2*(resolution J)+2) (divisions (resolution J)) L s t u d)
    (deg : lower ≤ (d:ℚ)/Fintype.card Q)
    (S : Finset X) (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
    Family (1/(Fintype.card Q:ℚ)) error (graph M ι s) S := by
  have hj := c.scale
  obtain ⟨data,pr,high,he⟩ := setup hj hn (coarse J) st p cal
  let G := graph M ι s
  let r := 1/(Fintype.card Q:ℚ)
  obtain ⟨τ,η,l,scale,band⟩ := c.band (fun a => mass r (close r G a S))
    (fun _ _ h => mass_mono data.pos.le (close_mono _ _ h _))
    (fun _ => mass_nonneg data.pos.le _) (data.max _)
  have width : J ≤ 2*resolution J + 1 := by have := (switching hj).trans (coarse J); omega
  apply CernySparseCover.uniform scale data high he (by norm_num [lower,precision]) deg S pr width
    (one_step M ι π p.onto sc) _ band
  intro x hx y hy edge
  obtain ⟨ne,h⟩ := mem_graph.mp edge
  exact indep _ hx _ hy ne.symm (h.mono (by have := cal.width; have := cal.inside; omega))

end CernyOnset
