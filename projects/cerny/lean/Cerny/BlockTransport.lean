module

public import Cerny.BlockCount
public import Cerny.Transport

/-!
# Blocks Contained in Merging-Graph Neighborhoods

Factor the action of word v as a composition of π and ι, taking the fibers of π as blocks.
Bound the number of blocks contained in a neighborhood by the number of merged pairs pulled back across a short word.
Counting the last t edges of a shortest merging word yields the lower bound 2t on total degree.
-/

@[expose] public section

namespace CernyBlockTransport

open Finset CernyBlockCount CernyThreshold CernyTransport CernyReturn
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
variable {π : Q → X} {G : Q → Finset Q} {Γ : X → Finset X} {d s t D F : ℕ}

/-- Set of indices of blocks completely contained in the neighborhood of q. -/
def whole (π : Q → X) (G : Q → Finset Q) (q : Q) :=
  univ.filter fun y => block π y ⊆ G q

@[simp] theorem mem_whole {q : Q} {y : X} :
    y ∈ whole π G q ↔ block π y ⊆ G q := by simp [whole]

theorem card_whole {q : Q} (sub : Γ (π q) ⊆ whole π G q) :
    (exceptions π G Γ q).card + (Γ (π q)).card = (whole π G q).card := by
  have he : exceptions π G Γ q = whole π G q \ Γ (π q) := by
    ext y
    simp [and_comm]
  rw [he]
  exact card_sdiff_add_card_eq_card sub

omit [DecidableEq Q] in
/-- Adding the weighted degree sum and the total degree of Γ gives twice the sum
counting each block's degree once per vertex in that block. -/
theorem weighted_identity (onto : Function.Surjective π) (Γ : X → Finset X) :
    (∑ x, (2 * excess π x + 1) * (Γ x).card) + (∑ x, (Γ x).card) =
      2 * ∑ q, (Γ (π q)).card := by
  rw [← sum_add_distrib, ← sum_block π (fun q => (Γ (π q)).card), mul_sum]
  apply sum_congr rfl
  intro x _
  have h : ∑ q ∈ block π x, (Γ (π q)).card = (block π x).card * (Γ x).card :=
    sum_const_nat fun q hq => by rw [mem_block.mp hq]
  rw [h, card_block onto]
  ring

/-- Subtract blocks already counted by Γ from the exception count to combine degree and exception errors. -/
theorem weighted_whole (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (sub : ∀ q, Γ (π q) ⊆ whole π G q) :
    (∑ q, (G q).card) + (∑ x, (Γ x).card) ≤
      2 * (Fintype.card Q - Fintype.card X)^2 + 2 * ∑ q, (whole π G q).card := by
  have hw := weighted onto symm Γ
  have hi := weighted_identity onto Γ
  have h : (∑ q, ((exceptions π G Γ q).card + (Γ (π q)).card)) = ∑ q, (whole π G q).card :=
    sum_congr rfl fun q _ => card_whole (sub q)
  rw [sum_add_distrib] at h
  omega

/-- Sum the sizes of intersections between each vertex's neighborhood and each block. -/
theorem degree_whole (onto : Function.Surjective π) (G : Q → Finset Q) (q : Q) :
    (G q).card ≤ Fintype.card Q - Fintype.card X + (whole π G q).card := by
  have he : exceptions π G (fun _ => ∅) q = whole π G q := by
    ext
    simp
  simpa only [Nat.add_zero] using
    (degree_le (Γ := fun _ => ∅) (G := G) onto q (d := 0) (k := (whole π G q).card)
      (by simp) (by rw [he]))

/-- Partition n vertices into m blocks with c = n − m. -/
def edgeBound (n m d F D : ℕ) :=
  min (2 * (n-m)^2 + (m + 2*(n-m))*d + 2*n*(F+D)) (n * (n-m+d+F+D))

theorem sum_le_of_whole (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (sub : ∀ q, Γ (π q) ⊆ whole π G q) (low : Fintype.card X * d ≤ ∑ x, (Γ x).card)
    (high : ∀ q, (whole π G q).card ≤ d+F+D) :
    ∑ q, (G q).card ≤ edgeBound (Fintype.card Q) (Fintype.card X) d F D := by
  apply le_min
  · have hw := weighted_whole onto symm sub
    have h₂ := sum_le_sum (s := univ) fun q _ => high q
    simp only [sum_const, Nat.nsmul_eq_mul, card_univ] at h₂
    have hc : Fintype.card Q = Fintype.card X + (Fintype.card Q - Fintype.card X) := by
      have := Fintype.card_le_of_surjective π onto
      omega
    nlinarith only [hw, low, h₂, congrArg (· * d) hc]
  · have h (q : Q) : (G q).card ≤ Fintype.card Q - Fintype.card X + d + F + D := by
      have h₁ := degree_whole onto G q
      have h₂ := high q
      omega
    simpa only [sum_const, Nat.nsmul_eq_mul, card_univ] using
      (sum_le_sum (s := univ) fun q _ => h q)

section Transport

variable (M : DFA α Q) (ι : X → Q) (v : List α) (π : Q → X)

/-- An edge on X at time s lifts to all pairs between blocks after first reading v. -/
theorem graph_subset_whole (factor : ∀ q, ι (π q) = M.evalFrom q v)
    (budget : v.length + s ≤ t) (q : Q) :
    graph M ι s (π q) ⊆ whole π (graph M id t) q := by
  intro y hy
  obtain ⟨hne, hm⟩ := mem_graph.mp hy
  apply mem_whole.mpr
  intro r hr
  have he := mem_block.mp hr
  subst y
  rw [factor, factor] at hm
  exact mem_graph.mpr ⟨fun e => hne (congrArg π e), hm.prepend v budget⟩

/-- Choose a short word u mapping ι x to q. Every block contained in the neighborhood of q
that is visited by X u pulls back to a merged pair for x. -/
theorem whole_le (factor : ∀ q, ι (π q) = M.evalFrom q v)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (t : ℕ) (q : Q) (x : X) :
    (whole π (graph M id t) q).card ≤ (graph M ι (t + Fintype.card Q) x).card + D := by
  obtain ⟨u,hu⟩ := one_step M id id Function.surjective_id sc (ι x) q
  change M.evalFrom (ι x) u.val = q at hu
  let f (y : X) := π (M.evalFrom (ι y) u.val)
  have hf (y : X) : ι (f y) = M.evalFrom (ι y) (u.val ++ v) := by
    rw [DFA.evalFrom_of_append]
    exact factor _
  have rk := rank u.val u.property
  rw [List.append_assoc] at rk
  have image := rank_lift M ι v π factor (u.val ++ v) f hf
  let W := whole π (graph M id t) q
  have back : (W ∩ univ.image f).card ≤ (graph M ι (t + Fintype.card Q) x).card := by
    apply card_le_card_of_surjOn f
    intro z hz
    obtain ⟨hw,hz⟩ := mem_inter.mp hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    have hg := mem_whole.mp hw (mem_block.mpr (show π (M.evalFrom (ι y) u.val) = f y from rfl))
    obtain ⟨hne, hm⟩ := mem_graph.mp hg
    change M.evalFrom (ι y) u.val ≠ q at hne
    change Merges M t q (M.evalFrom (ι y) u.val) at hm
    rw [← hu] at hne hm
    have hl := u.property
    exact ⟨y, mem_graph.mpr ⟨fun e => hne (by rw [e]), hm.prepend u.val (by omega)⟩, rfl⟩
  have hsum := card_union_add_card_inter W (univ.image f)
  have cap := card_le_univ (W ∪ univ.image f)
  change W.card ≤ _
  omega

theorem exceptions_le (factor : ∀ q, ι (π q) = M.evalFrom q v)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : ∀ x, d ≤ (graph M ι s x).card)
    (high : ∀ x, (graph M ι (t + Fintype.card Q) x).card ≤ d + F) (q : Q) :
    (exceptions π (graph M id t) (graph M ι s) q).card ≤ F + D := by
  have he := card_whole (graph_subset_whole M ι v π factor budget q)
  have hw := whole_le M ι v π factor sc rank t q (π q)
  have h₁ := low (π q)
  have h₂ := high (π q)
  omega

/-- Since the starting point can be chosen freely, total degree is bounded using only before-and-after average degrees. -/
theorem sum_le_of_average (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : Fintype.card X * d ≤ ∑ x, (graph M ι s x).card)
    (high : ∑ x, (graph M ι (t + Fintype.card Q) x).card ≤ Fintype.card X * (d + F)) :
    ∑ q, (graph M id t q).card ≤ edgeBound (Fintype.card Q) (Fintype.card X) d F D := by
  apply sum_le_of_whole onto (sym M id t) (graph_subset_whole M ι v π factor budget) low
  intro q
  have h := sum_le_sum (s := univ) fun x _ => whole_le M ι v π factor sc rank t q x
  rw [sum_add_distrib, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, card_univ] at h
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos_iff.mpr ⟨π q⟩)
  rw [mul_add]
  exact h.trans (Nat.add_le_add_right high _)

/-- Uses only the degree lower bound at time s and the upper bound at time t+n. -/
theorem sum_le (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : ∀ x, d ≤ (graph M ι s x).card)
    (high : ∀ x, (graph M ι (t + Fintype.card Q) x).card ≤ d + F) :
    ∑ q, (graph M id t q).card ≤ edgeBound (Fintype.card Q) (Fintype.card X) d F D := by
  apply sum_le_of_average M ι v π factor onto sc budget rank
  · simpa only [sum_const, Nat.nsmul_eq_mul, card_univ] using
      (sum_le_sum (s := univ) fun x _ => low x)
  · simpa only [sum_const, Nat.nsmul_eq_mul, card_univ] using
      (sum_le_sum (s := univ) fun x _ => high x)

end Transport

/-! ## Lower Bound from a Shortest Merging Word -/

/-- Exhibiting t distinct undirected edges gives a total degree of at least 2t. -/
theorem twice_le_sum (symm : ∀ q r, r ∈ G q ↔ q ∈ G r) (a b : Fin t → Q)
    (distinct : ∀ i, a i ≠ b i)
    (unique : Function.Injective (fun i => ({a i,b i} : Finset Q)))
    (inside : ∀ i, b i ∈ G (a i)) :
    2*t ≤ ∑ q, (G q).card := by
  have row_bound (q : Q) : ∑ i, flag ({a i,b i} : Finset Q) q ≤ (G q).card := by
    let J := univ.filter fun i => q ∈ ({a i,b i} : Finset Q)
    have hJ : ∑ i, flag ({a i,b i} : Finset Q) q = J.card := by
      unfold flag
      rw [← sum_filter]
      simp [J]
    have sub : J.image (fun i => ({a i,b i} : Finset Q)) ⊆
        (G q).image (fun r => ({q,r} : Finset Q)) := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have h := (mem_filter.mp hi).2
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_image.mpr ⟨b i, inside i, rfl⟩
      · exact mem_image.mpr ⟨a i, (symm _ _).mp (inside i), pair_comm _ _⟩
    rw [hJ, ← card_image_of_injective J unique]
    exact (card_le_card sub).trans card_image_le
  have h := sum_le_sum (s := univ) fun q _ => row_bound q
  have hc (i) : ({a i,b i} : Finset Q).card = 2 := card_pair_eq_two_iff.mpr (distinct i)
  rw [sum_comm] at h
  simp_rw [sum_flag, hc] at h
  simpa [mul_comm] using h

variable {M : DFA α Q} {x y : Q}

/-- The last t steps of a shortest merging word of length l yield t distinct edges in the time-t graph. -/
theorem twice_le_of_path {l : ℕ} (P : ShortestPath M l x y) (ht : t ≤ l) :
    2*t ≤ ∑ q, (graph M id t q).card := by
  let f : Fin t → Fin l := fun i => ⟨l-t+i.val, by omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    simp only [f] at hv
    omega
  apply twice_le_sum (sym M id t) (fun i => P.left (f i)) (fun i => P.right (f i))
    (fun i => P.distinct (f i)) (P.unique.comp inj)
  intro i
  exact mem_graph.mpr ⟨(P.distinct (f i)).symm,
    (P.merge_at (f i)).mono (by simp only [f]; omega)⟩

/-- Assume the automaton is synchronizing and some pair does not merge within length t. -/
theorem twice_le_of_sync (hsync : Sync M) (apart : ¬ Merges M t x y) :
    2*t ≤ ∑ q, (graph M id t q).card := by
  obtain ⟨w,p,hp⟩ := hsync
  have hit : ∃ l, Merges M l x y := ⟨w.length, w, le_rfl, (hp x).trans (hp y).symm⟩
  have h := Nat.find_spec hit
  have lt : t < Nat.find hit := lt_of_not_ge fun he => apart (h.mono he)
  have prev : ¬ Merges M (Nat.find hit - 1) x y := Nat.find_min hit (by omega)
  obtain ⟨P⟩ := shortestPath_exists h prev
  exact twice_le_of_path P lt.le

/-- If an unmerged pair remains at time t, then 2t is bounded via the graph's total degree. -/
theorem time_le (M : DFA α Q) (ι : X → Q) (v : List α) (π : Q → X)
    (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M) (apart : ¬ Merges M t x y)
    (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : ∀ x, d ≤ (graph M ι s x).card)
    (high : ∀ x, (graph M ι (t + Fintype.card Q) x).card ≤ d + F) :
    2*t ≤ edgeBound (Fintype.card Q) (Fintype.card X) d F D :=
  (twice_le_of_sync hsync apart).trans (sum_le M ι v π factor onto sc budget rank low high)

/-- Upper bound on time using before-and-after average degrees. -/
theorem time_le_of_average (M : DFA α Q) (ι : X → Q) (v : List α) (π : Q → X)
    (factor : ∀ q, ι (π q) = M.evalFrom q v) (onto : Function.Surjective π)
    (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M) (apart : ¬ Merges M t x y)
    (budget : v.length + s ≤ t)
    (rank : ∀ u : List α, u.length < Fintype.card Q →
      Fintype.card X ≤ (univ.image fun q => M.evalFrom q (v ++ u ++ v)).card + D)
    (low : Fintype.card X * d ≤ ∑ x, (graph M ι s x).card)
    (high : ∑ x, (graph M ι (t + Fintype.card Q) x).card ≤ Fintype.card X * (d + F)) :
    2*t ≤ edgeBound (Fintype.card Q) (Fintype.card X) d F D :=
  (twice_le_of_sync hsync apart).trans
    (sum_le_of_average M ι v π factor onto sc budget rank low high)

end CernyBlockTransport
