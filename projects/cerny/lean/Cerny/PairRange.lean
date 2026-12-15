module

public import Cerny.PairWindow

/-!
# Common Neighborhood of a Merging Pair

Apply a word merging two vertices to z across the whole core. If the image is large,
many vertices remain in z's neighborhood; up to exceptions, their preimages all form
triangles with the same pair and lie in one neighborhood of the shared-pair graph.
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

open CernyPairCover

local notation "normFactor" => ((10:ℚ)^12/(1-C))
local notation "bigMass" => (((10:ℚ)^12/(1-C))*(1/(Fintype.card Q:ℚ)))
local notation "returning" => (CernyReturn.machine M ι π)
variable {t z : ℚ}


variable {U : Fin n → X → ℚ} {B : X → Finset X}
variable {t₀ : ℕ}

omit [DecidableEq Q] [DecidableEq X] in
theorem few_bad (p : Pattern returning (graph M ι s) e error pairError S U B)
    (w : X) : mass e (B w) ≤ 1/10^60 := by
  have h := p.row w
  unfold error pairError at h
  linarith only [h]

theorem Scene.visible (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (F : X → X) (real : Realizes M ι E F) :
    (1-C)*(Rstar)-1/10^15 ≤ mass e (Finset.univ.image F) := by
  obtain ⟨D,path⟩ := CernyHoles.path M ι E
  have tm : E ≤ N^2 := by
    have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
    have limit := (bounds np (f.ready.fine.trans f.size) f.small (Fintype.card X)).2.2
    have a : (E:ℚ)/(N:ℚ)^2 ≤ 1 := by
      unfold length
      linarith only [limit,pow_le_pow_left₀ f.model.pos small 2]
    rwa [div_le_one (by positivity),← Nat.cast_pow,Nat.cast_le] at a
  have step := f.stay dur small path (i := 1) (by simpa)
  have low := (le_div_iff₀ (sub_pos.mpr f.lt)).mp
    (show (Rstar)-1/10^16 ≤ CernyHoles.size e D 1/(1-C) by linarith only [step])
  have le := path.min 1 F (by simpa only [one_mul] using real)
  have cmp : CernyHoles.size e D 1 ≤ mass e (Finset.univ.image F) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)
  linarith only [low,cmp,f.model.pos]

theorem Scene.common (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (p : Pattern returning (graph M ι s) e error pairError S U B)
    (two : CernyCliqueGrowth.Ready M ι s B 2 E)
    (time : E+t₀ ≤ s) (w : X)
    (degree : (1-C)*(1-(Rstar)+z)+3/10^8 ≤ mass e (graph M ι t₀ w)) :
    ∃ (b c : X) (Z : Finset X), z*10^12+1/10^64 ≤ mass bigMass Z ∧
      overlap U b c ≤ 1/10^11 ∧
      ∀ w ∈ Z, overlap U b w ≤ 1/10^11 ∧ overlap U c w ≤ 1/10^11 := by
  obtain ⟨A,card,good,F,word,len,act,both⟩ := two w
  have real : Realizes M ι E F := ⟨word,len,act⟩
  obtain ⟨b,c,ne,rfl⟩ := card_eq_two.mp card
  have hb : b ∈ ({b,c} : Finset X) := mem_insert_self _ _
  have hc : c ∈ ({b,c} : Finset X) := by simp
  obtain ⟨edge,free⟩ := good b hb c hc ne
  let Z := (Finset.univ.filter fun q => F q ∈ graph M ι t₀ w) \ (B b ∪ B c)
  have total : mass e (graph M ι t₀ w ∩ Finset.univ.image F) ≤
      mass e Z + 2/10^60 := by
    have sub : graph M ι t₀ w ∩ Finset.univ.image F ⊆ (Z ∪ (B b ∪ B c)).image F := by
      intro q hq
      obtain ⟨hq,hf⟩ := mem_inter.mp hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      apply mem_image_of_mem
      by_cases bad : i ∈ B b ∪ B c
      · exact mem_union_right _ bad
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,bad⟩)
    have hr : 0 ≤ e := by positivity
    apply ((mass_mono hr sub).trans (mass_image hr _ _)).trans
    linarith only [mass_union e Z (B b ∪ B c),mass_union e (B b) (B c),
      mass_nonneg hr (Z ∩ (B b ∪ B c)),mass_nonneg hr (B b ∩ B c),few_bad p b,few_bad p c]
  have count : (1-C)*z+1/10^9 ≤ mass e Z := by
    have high := (mass_mono (by positivity : 0 ≤ e)
      (subset_univ (graph M ι t₀ w ∪ Finset.univ.image F))).trans_eq f.univ
    linarith only [f.visible dur small F real,degree,
      mass_union e (graph M ι t₀ w) (Finset.univ.image F),high,total]
  have connect (q : X) (h : q ∈ Z) :
      overlap U b q ≤ 1/10^11 ∧ overlap U c q ≤ 1/10^11 := by
    obtain ⟨adj,off⟩ := mem_sdiff.mp h
    obtain ⟨diff,merge⟩ := mem_graph.mp (mem_filter.mp adj).2
    have link {x : X} (hx : x ∈ ({b,c} : Finset X)) (avoid : q ∉ B x) :
        overlap U x q ≤ 1/10^11 := by
      have same := both x hx
      have l : q ∈ graph M ι s x := by
        apply mem_graph.mpr
        refine ⟨fun eq => diff ((congrArg F eq).trans same),real.pull ?_ time⟩
        rw [same]
        exact merge
      exact (p.edge x q l avoid).trans (by norm_num [error,pairError])
    exact ⟨link hb (fun j => off (mem_union_left _ j)),
      link hc (fun j => off (mem_union_right _ j))⟩
  exact ⟨b,c,Z,f.scale_lower Z count,
    (p.edge b c edge free).trans (by norm_num [error,pairError]),connect⟩

end CernyWindows
