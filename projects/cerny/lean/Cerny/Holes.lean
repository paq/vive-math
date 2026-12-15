module

public import Cerny.Onset

/-!
# Prefixes Mostly Avoiding a Neighborhood

Construct a sparse cover from an independent set exceeding 1/3 of the core.
Merge two non-exceptional vertices early and map them to a target vertex.
If many neighbors of the target remained in the prefix image, an exception-free triangle would arise;
hence the prefix avoids the target neighborhood up to a few vertices.
-/

@[expose] public section

namespace CernyHoles

open Finset CernyExpansion CernyRanks CernyTransport CernyThreshold CernySparseCover CernyReturn
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {s t ℓ : ℕ}
variable {r δ γ ε : ℚ} {S : Finset X}

def Realizes (M : DFA α Q) (ι : X → Q) (l : ℕ) (f : X → X) :=
  ∃ w : List α, w.length ≤ l ∧ ∀ x, M.evalFrom (ι x) w = ι (f x)

def Holes (M : DFA α Q) (ι : X → Q) (r : ℚ) (ℓ t : ℕ) (ε : ℚ) :=
  ∀ z : X, ∃ f, Realizes M ι ℓ f ∧ mass r (graph M ι t z ∩ univ.image f) ≤ ε

omit [Fintype Q] [Fintype X] [DecidableEq X] in
theorem Realizes.append {f g : X → X}
    (a : Realizes M ι s f) (b : Realizes M ι t g) :
    Realizes M ι (s+t) (g ∘ f) := by
  obtain ⟨u,hu,x⟩ := a
  obtain ⟨w,hw,y⟩ := b
  exact ⟨u ++ w,by rw [List.length_append]; omega,
    fun z => by rw [DFA.evalFrom_of_append,x,y]; rfl⟩

omit [Fintype Q] [Fintype X] [DecidableEq X] in
theorem Realizes.pull {f : X → X} {x y : X} (a : Realizes M ι s f)
    (b : Merges M t (ι (f x)) (ι (f y))) (h : s+t ≤ ℓ) : Merges M ℓ (ι x) (ι y) := by
  obtain ⟨u,hu,c⟩ := a
  rw [← c,← c] at b
  exact b.prepend u (by omega)

omit [Fintype Q] in
private theorem triangle {E : X → Finset X} {x y z : X}
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (avoid : ∀ H : Finset X, (∀ x ∈ H, ∀ y ∈ H,
      x ≠ y → y ∈ graph M ι t x ∧ y ∉ E x) →
      H.card*(mass r S-5*δ) ≤ mass r (univ : Finset X) + H.card^2*γ)
    (large : mass r (univ : Finset X)+9*γ < 3*(mass r S-5*δ))
    (xy : y ∈ graph M ι t x) (xz : z ∈ graph M ι t x) (yz : z ∈ graph M ι t y)
    (a : y ∉ E x) (b : z ∉ E x) (c : z ∉ E y) : False := by
  have h₁ := (sym M ι t _ _).mp xy
  have h₂ := (sym M ι t _ _).mp xz
  have h₃ := (sym M ι t _ _).mp yz
  have d : x ∉ E y := fun h => a (symm _ _ h₁ xy h)
  have e : x ∉ E z := fun h => b (symm _ _ h₂ xz h)
  have g : y ∉ E z := fun h => c (symm _ _ h₃ yz h)
  have no := avoid {x,y,z} (by
    intro u hu w hw ne
    simp only [mem_insert,mem_singleton] at hu hw
    rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> first
    | exact (ne rfl).elim
    | exact ⟨by assumption,by assumption⟩)
  have card : ({x,y,z} : Finset X).card = 3 := by
    simp [(mem_graph.mp xy).1.symm,(mem_graph.mp xz).1.symm,(mem_graph.mp yz).1.symm]
  rw [card] at no
  push_cast at no
  linarith only [no,large]

theorem create (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 < r) (tot : mass r (univ : Finset X) ≤ 1)
    (hg : 0 < γ) (hd : 0 ≤ δ) (err : 6*δ ≤ ε*γ)
    (fam : Family r δ (graph M ι t) S)
    (large : mass r (univ : Finset X)+9*γ < 3*(mass r S-5*δ))
    {u : ℕ} (degree : ∀ x, 3*δ < mass r (graph M ι u x)*γ)
    (short : u + Fintype.card Q + v.length ≤ ℓ) (budget : ℓ ≤ t) :
    Holes M ι r ℓ (t-ℓ) ε := by
  obtain ⟨E,row,symm,avoid⟩ := prohibited hr.le tot hd hg.le fam
  let x := π M.start
  obtain ⟨y,edge,free⟩ := not_subset.mp
    (show ¬ graph M ι u x ⊆ E x from fun h => (degree x).not_ge
      ((mul_le_mul_of_nonneg_right (mass_mono hr.le h) hg.le).trans (row x)))
  have xy : y ∈ graph M ι t x := graph_mono (by omega : u ≤ t) edge
  obtain ⟨_,w,hw,eq⟩ := mem_graph.mp edge
  intro z
  obtain ⟨a,ha⟩ := core.onto z
  obtain ⟨w₀,e⟩ := sc (M.evalFrom (ι x) w) a
  let q := M.evalFrom (ι x) w
  obtain ⟨b,hb,hit⟩ := short_detect M {q} id
    (fun y => if y = a then 1 else 0) ⟨w₀,by simp [q,e]⟩
  have h : M.evalFrom q b = a := by simpa using hit
  let f (j : X) := π (M.evalFrom (M.evalFrom (ι j) w) b)
  have real : Realizes M ι ℓ f :=
    ⟨w ++ b ++ v,by rw [List.length_append,List.length_append]; omega,
      fun j => by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]; exact (core.factor _).symm⟩
  have xz : f x = z := (congrArg π h).trans ha
  have yz : f y = z := by unfold f; rw [← eq]; exact xz
  refine ⟨f,real,?_⟩
  have sub : graph M ι (t-ℓ) z ∩ univ.image f ⊆ (E x ∪ E y).image f := by
    intro b hb
    obtain ⟨adj,im⟩ := mem_inter.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp im
    obtain ⟨ne,m⟩ := mem_graph.mp adj
    have left {i : X} (hi : f i = z) : j ∈ graph M ι t i := by
      apply mem_graph.mpr
      refine ⟨fun e => ne ((congrArg f e).trans hi),real.pull ?_ (by omega : ℓ + (t-ℓ) ≤ t)⟩
      rw [hi]
      exact m
    apply mem_image_of_mem
    by_contra off
    exact triangle symm avoid large xy (left xz) (left yz) free
      (fun h => off (mem_union_left _ h)) (fun h => off (mem_union_right _ h))
  refine ((mass_mono hr.le sub).trans (mass_image hr.le _ _)).trans ?_
  apply le_of_mul_le_mul_right _ hg
  have up := mul_le_mul_of_nonneg_right (show mass r (E x ∪ E y) ≤ mass r (E x) + mass r (E y) by
    linarith only [mass_union r (E x) (E y),mass_nonneg hr.le (E x ∩ E y)]) hg.le
  linarith only [up,row x,row y,err]

end CernyHoles
