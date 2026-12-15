module

public import Cerny.ContactHits
public import Cerny.Holes

/-!
# Increasing Sample Coverage at Each Additional Merge

Add a new vertex to the source set mapped to a target state. Expressing the iteration
in terms of the added fraction simultaneously tracks the remaining common neighborhood size.
-/

@[expose] public section

namespace CernyContact

open Finset CernyRanks CernyThreshold CernyReturn CernyTransport CernyExpansion CernyHoles
open CernyCoverage CernyOscillation
open scoped Classical

variable {α Q V I : Type*} [Fintype Q] [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α Q} {ι : V → Q} {π : Q → V} {v : List α}
variable {F : I → Finset V} {r a : ℚ} {j ℓ s u b : ℕ}
variable {f : V → V} {z : V} {A : Finset V}

local notation "μ" => mass r (univ : Finset V)

def Gather (M : DFA α Q) (ι : V → Q) (F : I → Finset V) (r a : ℚ) (j ℓ : ℕ) : Prop :=
  ∀ z, ∃ (A : Finset V) (f : V → V), Realizes M ι ℓ f ∧ (∀ x ∈ A, f x = z) ∧
    (j:ℚ)*(a-1/10^9) ≤ mass r (univ : Finset V)*hits F A

noncomputable def incoming (M : DFA α Q) (ι : V → Q) (f : V → V) (u : ℕ) (z : V) :=
  univ.filter fun x => f x ∈ graph M ι u z

omit [Fintype Q] in
theorem common (real : Realizes M ι ℓ f) (same : ∀ x ∈ A, f x = z) (room : ℓ+u ≤ s) :
    Common (graph M ι s) A (incoming M ι f u z) := by
  intro x hx y hy
  obtain ⟨ne,merge⟩ := mem_graph.mp (mem_filter.mp hy).2
  apply mem_graph.mpr
  refine ⟨fun eq => ne ((congrArg f eq).trans (same x hx)),real.pull ?_ room⟩
  rw [same x hx]
  exact merge

omit [Fintype Q] in
theorem incoming_mass (hr : 0 ≤ r) (M : DFA α Q) (ι : V → Q) (f : V → V) (u : ℕ) (z : V) :
    mass r (graph M ι u z ∩ univ.image f) ≤ mass r (incoming M ι f u z) := by
  refine (mass_mono hr ?_).trans (mass_image hr f _)
  intro y hy
  obtain ⟨m,i⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp i
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,m⟩)

omit [Fintype Q] in
theorem initial (h : Tests (graph M ι s) r a F) (big : 1/2 ≤ μ) :
    ∃ x, a-1/10^9 ≤ μ*hits F {x} := by
  obtain ⟨x,_,bound⟩ := h.next (A := ∅) (Z := univ) (by simp [Common]) (by linarith only [big])
  have zero : hits F ∅ = 0 := by simp [hits,seen,avg]
  rw [zero,mul_zero,zero_add] at bound
  exact ⟨x,bound⟩

omit [Fintype Q] in
theorem Gather.finish (h : Tests (graph M ι s) r a F) (ready : Gather M ι F r a j ℓ)
    (pos : 1 ≤ j) (room : ℓ+u ≤ s) (z : V) :
    ∃ f, Realizes M ι ℓ f ∧
      (t ≤ mass r (graph M ι u z ∩ univ.image f) →
        (j:ℚ)*(a-1/10^9) + mass r (graph M ι u z ∩ univ.image f) + a ≤ μ + 11/10^6) := by
  obtain ⟨A,f,real,same,many⟩ := ready z
  refine ⟨f,real,fun large => ?_⟩
  have jp : 0 < (j:ℚ) := by exact_mod_cast (by omega : 0 < j)
  have hp : 0 < μ*hits F A := lt_of_lt_of_le (mul_pos jp (by linarith only [h.low])) many
  have le := incoming_mass h.pos.le M ι f u z
  linarith only [h.cap (common real same room) (large.trans le) hp,le,many]

private theorem deliver (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (real : Realizes M ι ℓ f) (same : ∀ x ∈ A, f x = z) {y : V}
    (edge : f y ∈ graph M ι u z)
    (cost : ℓ+u+Fintype.card Q+v.length ≤ b) (z' : V) :
    ∃ g, Realizes M ι b g ∧ ∀ x ∈ insert y A, g x = z' := by
  obtain ⟨_,w,hw,eq⟩ := mem_graph.mp edge
  obtain ⟨p,hp⟩ := core.onto z'
  let q := M.evalFrom (ι z) w
  obtain ⟨w₀,h₀⟩ := sc q p
  obtain ⟨d,hd,hit⟩ := short_detect M {q} id
    (fun x => if x = p then 1 else 0) ⟨w₀,by simp [h₀]⟩
  have reach : M.evalFrom q d = p := by simpa using hit
  let g := fun j => π (M.evalFrom (M.evalFrom (ι j) w) d)
  have act : Realizes M ι (b-ℓ) g :=
    ⟨w ++ d ++ v,by simp only [List.length_append]; omega,fun x => by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]; exact (core.factor _).symm⟩
  have both : g z = z' := (congrArg π reach).trans hp
  refine ⟨g ∘ f,by simpa only [Nat.add_sub_of_le (by omega : ℓ ≤ b)] using real.append act,?_⟩
  intro x hx
  rw [Function.comp_apply]
  rcases mem_insert.mp hx with rfl|old
  · unfold g; rw [← eq]; exact both
  rw [same _ old]
  exact both

theorem gather_two (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (h : Tests (graph M ι s) r a F) (big : 1/2 ≤ μ) (before : u ≤ s)
    (deg : ∀ x, 1/10^20 ≤ mass r (graph M ι u x))
    (cost : u+Fintype.card Q+v.length ≤ b) : Gather M ι F r a 2 b := by
  obtain ⟨x,high⟩ := initial h big
  have sub : Common (graph M ι s) {x} (graph M ι u x) := by
    intro q hq
    rw [mem_singleton.mp hq]
    exact graph_mono before
  obtain ⟨y,edge,add⟩ := h.next sub (deg x)
  intro z
  have real : Realizes M ι 0 id := ⟨[],le_rfl,fun _ => rfl⟩
  obtain ⟨g,act,both⟩ := deliver core sc real (A := {x}) (z := x)
    (fun q hq => mem_singleton.mp hq) (y := y) edge (by simpa using cost) z
  refine ⟨_,g,act,both,?_⟩
  push_cast
  linarith only [high,add]

theorem Gather.grow (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (h : Tests (graph M ι s) r a F) (ready : Gather M ι F r a j ℓ)
    (room : ℓ+u ≤ s) (fail : ¬Holes M ι r ℓ u (1/10^20))
    (cost : ℓ+u+Fintype.card Q+v.length ≤ b) : Gather M ι F r a (j+1) b := by
  obtain ⟨z,hz⟩ := not_forall.mp fail
  obtain ⟨A,f,real,same,many⟩ := ready z
  have high : 1/10^20 ≤ mass r (graph M ι u z ∩ univ.image f) :=
    (lt_of_not_ge (fun q => hz ⟨f,real,q⟩)).le
  obtain ⟨y,hy,add⟩ := h.next (common real same room)
    (high.trans (incoming_mass h.pos.le M ι f u z))
  intro z'
  obtain ⟨g,act,both⟩ := deliver core sc real same (mem_filter.mp hy).2 cost z'
  refine ⟨_,g,act,both,?_⟩
  rw [Nat.cast_succ]
  linarith only [many,add]

end CernyContact
