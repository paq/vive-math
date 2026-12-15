module

public import Cerny.PairLadder
public import Cerny.Crowding

/-!
# Measuring Pairwise Overlap on a Merge Graph

Select an interval with small degree variation in the merge graph. The induced core automaton
is synchronizing and 1-step transitive; verify both overlap and expansion hypotheses on the same interval.
-/

@[expose] public section

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s u d J L n m R T ℓ j i : ℕ} {x y c a b : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))

open CernySurvival CernyCutAverage
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

open CernyManyInputs

open CernyPairCover CernySparseCover

local notation "normFactor" => ((10:ℚ)^12/(1-C))
local notation "bigMass" => (((10:ℚ)^12/(1-C))*(1/(Fintype.card Q:ℚ)))
local notation "returning" => (CernyReturn.machine M ι π)
variable {t z : ℚ}

variable {t₀ : ℕ}

omit [DecidableEq X] in
theorem Scene.rescale (_f : Scene M ι π v J) (S : Finset X) :
    mass bigMass S = normFactor * mass e S := by unfold mass; ring

theorem Scene.scale_lower (f : Scene M ι π v J) (S : Finset X) {p : ℚ}
    (low : (1-C)*p+1/10^9 ≤ mass e S) :
    p*10^12+1/10^64 ≤ mass bigMass S := by
  rw [f.rescale,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr f.lt)]
  linarith only [low,f.model.pos]

theorem Scene.return_flow (f : Scene M ι π v J) (small : C ≤ 1/2)
    (cal : Window M ι v J L s t₀ u d) : Flow returning bigMass := by
  have jp := f.ready.scale
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hp := sub_pos.mpr f.lt
  refine ⟨by positivity,?_,one_step M ι π f.core.onto f.sc,sync M ι π f.reset,?_⟩
  · rw [f.rescale,f.univ,div_mul_cancel₀ _ hp.ne']
  intro w hw A
  have sz : 1000000 ≤ resolution J := by
    have l := (switching jp).trans (coarse J)
    have hj := f.ready.fine
    unfold precision at hj
    omega
  obtain ⟨data,pr,_,_⟩ := setup jp f.large (coarse J) f.stable f.core cal
  have loss := (pr w (by omega)).loss A
  have h := pow_le_pow_left₀ (by positivity) f.ready.tiny 2
  have cap := pow_le_pow_left₀ (by positivity) h 3
  rw [f.rescale,f.rescale,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
  linarith only [loss,cap,data.cost,small]

theorem Scene.pattern (f : Scene M ι π v J) (cal : Window M ι v J L s t₀ u d)
    (deg : lower ≤ (d:ℚ)/N) (S : Finset X) (ind : Apart M ι L S) :
    ∃ n : ℕ, 0 < n ∧ ∃ (U : Fin n → X → ℚ) (B : X → Finset X),
      Pattern returning (graph M ι s) e error pairError S U B := by
  have hj := f.ready.scale
  obtain ⟨data,pr,high,he⟩ := setup hj f.large (coarse J) f.stable f.core cal
  let G := graph M ι s
  obtain ⟨τ,η,l,sc,band⟩ := f.ready.band (fun a => mass e (close e G a S))
      (fun _ _ h => mass_mono data.pos.le (close_mono _ _ h _))
      (fun _ => mass_nonneg data.pos.le _) (data.max _)
  have width : J ≤ 2*resolution J + 1 := by have := (switching hj).trans (coarse J); omega
  apply CernyPairCover.pattern sc data high he (by norm_num [CernyOnset.lower,precision]) deg S pr width
    (one_step M ι π f.core.onto f.sc) _ band
  intro x hx y hy edge
  obtain ⟨ne,h⟩ := mem_graph.mp edge
  exact ind _ hx _ hy ne.symm (h.mono (by have := cal.width; have := cal.inside; omega))

theorem Scene.begin_pair (f : Scene M ι π v J) (cal : Window M ι v J L s t₀ u d)
    (hs : 1 < S.card) (ind : Apart M ι L S) (le : E ≤ s)
    {U : Fin n → X → ℚ} {B : X → Finset X}
    (p : Pattern returning (graph M ι s) e error pairError S U B) :
    CernyCliqueGrowth.Ready M ι s B 2 E := by
  let m := Fintype.card X
  let l := (N-m)^2/2 + N^2/10^16
  have j := f.ready.scale
  have jp : 0 < J := by omega
  have np := jp.trans_le f.size
  obtain ⟨rl,time,_⟩ := bounds np (f.ready.fine.trans f.size) f.small m
  obtain ⟨s',t',u',d',mid⟩ := f.window rl
  have len : l+W ≤ s := le
  have ll : l ≤ L := by have := cal.width; have := cal.inside; omega
  have deg := f.dense mid hs (ind.earlier ll) time
  obtain ⟨data,_⟩ := setup j f.large (coarse J) f.stable f.core mid
  have z := deg.trans (data.degree (π M.start))
  have initial := CernyCliqueGrowth.initial f.core
    ((by norm_num [CernyOnset.lower,precision] : (1:ℚ)/10^24 < lower).trans_le z)
  have h : s' ≤ l := ((Nat.le_add_left _ _).trans_eq mid.width).trans mid.inside
  have b : N+v.length ≤ W := span_large jp _ _
  apply CernyCliqueGrowth.grow f.core f.sc data.pos.le (by norm_num [pairError]) p.row p.symm
    _ _ CernyCliqueGrowth.start initial
  · change 0+s'+N+v.length ≤ l+W
    omega
  · norm_num [error,pairError]
  · omega

end CernyWindows
