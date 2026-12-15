module

public import Cerny.Holes

/-!
# Lowering the minimum rank with neighborhood-avoiding words

Pick a preimage x of a state z remaining in the suffix image A. Every preimage of a state
in A that merges with z lies in the neighborhood of x. Hence prepending a prefix that avoids
the neighborhood of x lowers the rank by nearly the degree of z in A.
-/

@[expose] public section

namespace CernyHoles

open Finset CernyExpansion CernyRanks CernyTransport CernyThreshold CernyLinkExtrema
open scoped Classical

variable {α β Q X : Type*} [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {s t ℓ j k : ℕ} {r p e ρ ε : ℚ}

/-- Minimizes the image size among words returning to the core embedded by ι. -/
theorem least (M : DFA α Q) (ι : X → Q) (t : ℕ) :
    ∃ f, Realizes M ι t f ∧ ∀ g, Realizes M ι t g → (univ.image f).card ≤ (univ.image g).card := by
  let P (a : ℕ) := ∃ f, Realizes M ι t f ∧ (univ.image f).card = a
  have ex : ∃ a, P a := ⟨_,id,⟨[],by simp,fun _ => rfl⟩,rfl⟩
  obtain ⟨f,hf,eq⟩ := Nat.find_spec ex
  exact ⟨f,hf,fun g h => eq.le.trans (Nat.find_min' ex ⟨g,h,rfl⟩)⟩

theorem remove (hr : 0 ≤ r) (h : Holes M ι r ℓ t ε)
    {f : X → X} (hf : Realizes M ι (j*ℓ) f)
    (time : j*ℓ+s ≤ t) (z : X) (hz : z ∈ univ.image f) :
    ∃ g, Realizes M ι ((j+1)*ℓ) g ∧
      mass r (univ.image g) + mass r (graph M ι s z ∩ univ.image f) ≤
        mass r (univ.image f) + ε := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,small⟩ := h x
  let A := univ.image f
  let B := univ.image (f ∘ b)
  let D := graph M ι s (f x) ∩ A
  refine ⟨f ∘ b,by rw [Nat.succ_mul,Nat.add_comm]; exact hb.append hf,?_⟩
  have sub : B ⊆ A := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem_univ (b u))
  have main : B ∩ D ⊆ (graph M ι t x ∩ univ.image b).image f := by
    intro y hy
    obtain ⟨im,hit⟩ := mem_inter.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp im
    have adj : f (b u) ∈ graph M ι s (f x) := (mem_inter.mp hit).1
    obtain ⟨ne,merge⟩ := mem_graph.mp adj
    exact mem_image_of_mem f (mem_inter.mpr
      ⟨mem_graph.mpr ⟨fun eq => ne (congrArg f eq),hf.pull merge time⟩,mem_image_of_mem _ (mem_univ _)⟩)
  have l := ((mass_mono hr main).trans (mass_image hr _ _)).trans small
  have u := mass_mono hr (union_subset sub (show D ⊆ A from inter_subset_right))
  change mass r B + mass r D ≤ mass r A + ε
  linarith only [l,u,mass_union r B D]

structure Path (M : DFA α Q) (ι : X → Q) (ℓ : ℕ) (F : ℕ → X → X) : Prop where
  real : ∀ j, Realizes M ι (j*ℓ) (F j)
  min : ∀ j f, Realizes M ι (j*ℓ) f → (univ.image (F j)).card ≤ (univ.image f).card

variable {F : ℕ → X → X}

theorem path (M : DFA α Q) (ι : X → Q) (ℓ : ℕ) :
    ∃ F, Path M ι ℓ F := by
  choose F real bound using fun j => least M ι (j*ℓ)
  exact ⟨F,real,bound⟩

def size (r : ℚ) (F : ℕ → X → X) (j : ℕ) := mass r (univ.image (F j))

theorem Path.mono (h : Path M ι ℓ F) (hr : 0 ≤ r) (a : ℕ) : size r F (a+1) ≤ size r F a := by
  obtain ⟨w,len,eq⟩ := h.real a
  have le := h.min (a+1) (F a) ⟨w,by rw [Nat.succ_mul]; omega,eq⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hr

theorem Path.cost {N : DFA β X} (h : Path M ι ℓ F) (holes : Holes M ι r ℓ t ε)
    (time : j*ℓ+s ≤ t) (data : Data (graph M ι s) r p e ρ 0)
    (pr : Preserves N (graph M ι s) r e k) (hk : parts ρ ≤ k)
    (one : ∀ x y, ∃ a, N.step x a = y) (sync : CernyReturn.Sync N)
    (he : 0 ≤ ε) {b a : ℚ} (cap : mass r (univ : Finset X) ≤ p + 2*b)
    (ha : 0 ≤ a) (small : a ≤ p) (le : a ≤ size r F j) :
    a*(2*(size r F j-b)-a) ≤ size r F j*(size r F j-size r F (j+1)) + ε + 16*ρ := by
  let A := univ.image (F j)
  have d : Data (graph M ι s) r p e ρ a := {data with ge := ha,le := small}
  have low := pollard d pr hk one sync (A := A) (B := A) le le
  have up : links r (graph M ι s) A A ≤ mass r A * (mass r A - size r F (j+1) + ε) := by
    apply links_upper data.pos.le
    intro z hz
    obtain ⟨g,hg,cost⟩ := remove data.pos.le holes (h.real j) time z hz
    have l : size r F (j+1) ≤ mass r (univ.image g) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.min _ _ hg)) data.pos.le
    unfold A at *
    linarith only [cost,l]
  change a*(2*(mass r A-b)-a) ≤ mass r A*(mass r A-size r F (j+1)) + ε + 16*ρ
  linarith only [low,up,mul_le_mul_of_nonneg_left cap ha,mul_le_mul_of_nonneg_right (data.max A) he]

end CernyHoles
