module

public import Cerny.ContactGrowth
public import Cerny.PairRange

/-!
# Common neighborhoods and independent sets in the merge graph

Merge two states early and send them to an arbitrary target state. We jointly bound
the fraction of states remaining in the target's neighborhood and three times the original independent set fraction.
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

open CernySparseCover
local notation "returning" => (CernyReturn.machine M ι π)
variable {t z : ℚ} {t₀ : ℕ}

theorem Scene.contact_family (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (small : C ≤ 1/2) (cal : Window M ι v J L s t₀ u d)
    (deg : CernyOnset.lower ≤ (d:ℚ)/N)
    (ind : Apart M ι L S) (ha : 1/10 ≤ mass e S) :
    ∃ n : ℕ, 0 < n ∧ ∃ F : Fin n → Finset X,
      CernyContact.Tests (graph M ι s) e (mass e S) F := by
  obtain ⟨data,pr,high,he⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core cal
  let G := graph M ι s
  obtain ⟨τ,η,k,sc,band⟩ := f.ready.band (fun a => mass e (close e G a S))
    (fun _ _ h => mass_mono data.pos.le (close_mono _ _ h _))
    (fun _ => mass_nonneg data.pos.le _) (data.max _)
  have src : CernyContact.Source returning e ((d:ℚ)/N)
      (e * (↑(2*(N/divisions (resolution J))):ℚ)) τ η k J G S := by
    refine ⟨data,pr,high,he,deg,sc,band,?_⟩
    intro x hx y hy edge
    obtain ⟨ne,h⟩ := mem_graph.mp edge
    exact ind _ hx _ hy ne.symm (h.mono (by have := cal.width; have := cal.inside; omega))
  exact src.tests f.ready hj (by rw [f.univ]; linarith only [small]) ha
    (one_step M ι π f.core.onto f.sc) (sync M ι π f.reset)

theorem Scene.contacts (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (small : C ≤ 1/2) (cal : Window M ι v J L s t₀ u d)
    (deg : CernyOnset.lower ≤ (d:ℚ)/N)
    (hs : 1 < S.card) (ind : Apart M ι L S) (ha : 1/10 ≤ mass e S) (time : E ≤ s) :
    ∃ n : ℕ, 0 < n ∧ ∃ F : Fin n → Finset X,
      CernyContact.Tests (graph M ι s) e (mass e S) F ∧
      CernyContact.Gather M ι F e (mass e S) 2 E := by
  obtain ⟨n,hn,F,h⟩ := f.contact_family hj small cal deg ind ha
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨n,hn,F,h,?_⟩
  let m := Fintype.card X
  let l := (N-m)^2/2 + N^2/10^16
  have j := f.ready.scale
  have jp : 0 < J := by omega
  have np := jp.trans_le f.size
  obtain ⟨rl,late,_⟩ := bounds np (f.ready.fine.trans f.size) f.small m
  obtain ⟨s',t',u',d',mid⟩ := f.window rl
  have len : l+W ≤ s := time
  have ll : l ≤ L := by have := cal.width; have := cal.inside; omega
  have degree := f.dense mid hs (ind.earlier ll) late
  obtain ⟨data,_⟩ := setup j f.large (coarse J) f.stable f.core mid
  have before : s' ≤ l := ((Nat.le_add_left _ _).trans_eq mid.width).trans mid.inside
  have travel : N+v.length ≤ W := span_large jp _ _
  apply CernyContact.gather_two f.core f.sc h (by rw [f.univ]; linarith only [small])
    (before.trans (by omega)) _ (by change s'+N+v.length ≤ l+W; omega)
  exact fun x => (by norm_num [CernyOnset.lower,precision] : (1:ℚ)/10^20 ≤ CernyOnset.lower).trans
    (degree.trans (data.degree x))

/-- Bounds the mass remaining in the neighborhood of each target state using the independent set at the same time. -/
theorem Scene.contact_holes (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (small : C ≤ 1/2) (cal : Window M ι v J L s t₀ u d)
    (deg : CernyOnset.lower ≤ (d:ℚ)/N) (hs : 1 < S.card)
    (ind : Apart M ι L S) (ha : 1/10 ≤ mass e S) (time : E+ℓ ≤ s) :
    Holes M ι e E ℓ (max (1/10^7) (1-C-3*mass e S+12/10^6)) := by
  obtain ⟨n,hn,F,h,gather⟩ := f.contacts hj small cal deg hs ind ha (by omega)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro z
  obtain ⟨P,real,size⟩ := gather.finish h (by decide) time z
  refine ⟨P,real,?_⟩
  rcases le_total CernyContact.t (mass e (graph M ι ℓ z ∩ Finset.univ.image P)) with ge|le
  · have b := size ge
    rw [f.univ] at b
    push_cast at b
    exact le_max_of_le_right (by linarith only [b])
  exact le_max_of_le_left le

/-- If the subsequent rank ratio is g, then even after merging two states a fraction of at least
2(y−delay)−(1−g) remains in the neighborhood. -/
theorem Scene.three_plus (f : Scene M ι π v J) (hj : CernyContact.classes ≤ J)
    (dur : Durable M J g) (small : C ≤ 1/2)
    (due : Due M ι J x t) (late : y ≤ height C t) (pay : delay C ≤ y)
    (ha : 1/10 ≤ 1-x)
    (live : (1-C)*(2*(y-delay C)-(1-(Rstar))) ≥ 1/10^7) :
    3*(1-x) + (1-C)*(2*(y-delay C)-(1-(Rstar))) ≤ 1-C + 12/10^6 := by
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  rw [← f.mass_eq] at ha ⊢
  have pay' : ((1:ℕ):ℚ)*delay C ≤ y := by simpa
  obtain ⟨s,t₀,u,d,cal,deg,time⟩ := f.now hs ind pay' late
  obtain ⟨s',t',u',d',old,prev,short⟩ := f.then_window hs ind pay' late
  simp only [one_mul,Nat.cast_one] at time prev short
  have close : L ≤ s+W := cal.close
  have high : CernyOnset.lower ≤ (d:ℚ)/N := by
    have pos := f.model.delay_pos.le.trans pay
    norm_num [CernyOnset.lower,precision]
    linarith only [deg,mul_nonneg (sub_nonneg.mpr f.lt.le) pos]
  obtain ⟨data,_⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core old
  let z := π M.start
  obtain ⟨P,real,cost⟩ := f.contact_holes hj small cal high hs ind ha (by omega : E+s' ≤ s) z
  have full := (mass_mono data.pos.le (subset_univ (graph M ι s' z ∪ Finset.univ.image P))).trans_eq f.univ
  rcases le_max_iff.mp cost with left|right
  · linarith only [data.degree z,prev,full,f.visible dur small P real,live,left,
      mass_union e (graph M ι s' z) (Finset.univ.image P)]
  linarith only [data.degree z,prev,full,f.visible dur small P real,right,
    mass_union e (graph M ι s' z) (Finset.univ.image P)]

end CernyWindows
