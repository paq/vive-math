module

public import Cerny.Transport
public import Mathlib.Data.Fintype.Prod

/-!
# Word images and first merges

The cardinality of the image of the state set is called the rank of a word.
Choose a word of minimum rank subject to a length bound.
We also show that any mergeable pair of points has a merging word of length at most n².
-/

@[expose] public section

namespace CernyRanks

open Finset CernyThreshold CernyReturn CernyTransport
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

def run (S : Finset Q) (w : List α) : Finset Q := S.image fun x => M.evalFrom x w

def states (w : List α) : Finset Q := run M univ w

omit [Fintype Q] in
theorem run_append (S : Finset Q) (u w : List α) : run M S (u ++ w) = run M (run M S u) w := by
  simp only [run, image_image, Function.comp_def, DFA.evalFrom_of_append]

omit [Fintype Q] in
theorem run_le (S : Finset Q) (w : List α) : (run M S w).card ≤ S.card :=
  card_image_le

omit [Fintype Q] in
theorem run_nonempty {S : Finset Q} (ne : S.Nonempty) (w : List α) : (run M S w).Nonempty :=
  ne.image _

theorem states_nonempty (w : List α) : (states M w).Nonempty :=
  run_nonempty M ⟨M.start, mem_univ _⟩ w

structure Minimum (t : ℕ) (v : List α) : Prop where
  short : v.length ≤ t
  low : ∀ w : List α, w.length ≤ t → (states M v).card ≤ (states M w).card

theorem minimum (t : ℕ) : ∃ v, Minimum M t v := by
  let P (r : ℕ) := ∃ v : List α, v.length ≤ t ∧ (states M v).card = r
  have ex : ∃ r, P r := ⟨_, [], Nat.zero_le _, rfl⟩
  obtain ⟨v, hv, hr⟩ := Nat.find_spec ex
  exact ⟨v, hv, fun w hw => hr.le.trans (Nat.find_min' ex ⟨w, hw, rfl⟩)⟩

omit [DecidableEq Q] in
theorem pair_time (hsync : Sync M) (x y : Q) :
    Merges M (Fintype.card Q ^ 2) x y := by
  obtain ⟨w, q, hw⟩ := hsync
  have ex : ∃ t, Merges M t x y := ⟨w.length, w, le_rfl, (hw x).trans (hw y).symm⟩
  have hit := Nat.find_spec ex
  by_cases h : Nat.find ex = 0
  · exact hit.mono (by omega)
  obtain ⟨P⟩ := shortestPath_exists hit (Nat.find_min ex (by omega))
  classical
  let pair (i : Fin (Nat.find ex)) := (P.left i, P.right i)
  have inj : Function.Injective pair := by
    intro i j e
    apply P.unique
    simpa only [pair, ShortestPath.edge] using
      congrArg (fun z : Q × Q => ({z.1, z.2} : Finset Q)) e
  apply hit.mono
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using Fintype.card_le_of_injective pair inj

omit [Fintype Q] in
theorem drop_of_merge {S : Finset Q} {x y : Q} {t : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (hm : Merges M t x y) :
    ∃ w : List α, w.length ≤ t ∧ (run M S w).card < S.card := by
  obtain ⟨w, hw, eq⟩ := hm
  refine ⟨w, hw, lt_of_le_of_ne (run_le M S w) fun h => ?_⟩
  exact hne (card_image_iff.mp h hx hy eq)

theorem drop (hsync : Sync M) (S : Finset Q) (hs : 1 < S.card) :
    ∃ w : List α, w.length ≤ Fintype.card Q ^ 2 ∧ (run M S w).card < S.card := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hs
  exact drop_of_merge M hx hy hne (pair_time M hsync x y)

section Projection

variable [Fintype X] [DecidableEq X] (ι : X → Q) (π : Q → X) (v : List α)

/-- Assign a separate type X to the image of v, specifying an embedding into the original states and a surjection onto the image. -/
structure Core : Prop where
  inj : Function.Injective ι
  onto : Function.Surjective π
  factor : ∀ q, ι (π q) = M.evalFrom q v

def toImage (q : Q) : ↥(states M v) := ⟨M.evalFrom q v, mem_image_of_mem _ (mem_univ q)⟩

theorem of_image : Core M (Subtype.val : ↥(states M v) → Q) (toImage M v) v := by
  refine ⟨Subtype.val_injective, ?_, fun _ => rfl⟩
  rintro ⟨x,hx⟩
  obtain ⟨q,_,eq⟩ := mem_image.mp hx
  exact ⟨q, Subtype.ext eq⟩

variable {M ι π v}

omit [Fintype X] [Fintype Q] in
theorem Core.run_image (p : Core M ι π v) (S : Finset Q) :
    (S.image π).image ι = run M S v := by
  simp only [image_image, Function.comp_def, p.factor, run]

theorem Core.range_eq (p : Core M ι π v) : univ.image ι = states M v := by
  have full : univ.image π = univ := by
    ext y
    obtain ⟨x, rfl⟩ := p.onto y
    exact iff_of_true (mem_image_of_mem _ (mem_univ _)) (mem_univ _)
  rw [states, ← p.run_image univ, full]

theorem Core.card (p : Core M ι π v) : Fintype.card X = (states M v).card := by
  rw [← p.range_eq, card_image_of_injective _ p.inj, card_univ]

omit [Fintype X] [DecidableEq X] in
theorem states_append (M : DFA α Q) (v w : List α) :
    ((states M v).image fun q => M.evalFrom q w).card = (states M (v ++ w)).card := by
  rw [states, states, run_append]
  rfl

theorem Core.neighbors (p : Core M ι π v) (l : ℕ) (x : X) :
    ((states M v).filter fun q => q ≠ ι x ∧ Merges M l (ι x) q).card =
      (graph M ι l x).card := by
  have he : (states M v).filter (fun q => q ≠ ι x ∧ Merges M l (ι x) q) =
      (graph M ι l x).image ι := by
    ext q
    rw [← p.range_eq, mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨y, _, rfl⟩, hne, hm⟩
      exact ⟨y, mem_graph.mpr ⟨fun h => hne (congrArg ι h), hm⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hne, hm⟩ := mem_graph.mp hy
      exact ⟨⟨_, mem_univ _, rfl⟩, fun h => hne (p.inj h), hm⟩
  rw [he, card_image_of_injective _ p.inj]

end Projection

end CernyRanks
