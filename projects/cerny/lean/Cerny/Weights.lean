module

public import Cerny.Trim

/-!
# Uniform Weight Upper Bound Preserving Genuine Independent Sets

Shrink S to T retaining almost all vertices, then shift both T and the complement of
its neighborhood by the same family of short words.
-/

@[expose] public section

namespace CernyTrim

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution
open CernyExpansion CernyLinkExtrema CernyOnset CernyOscillation
open CernyCoverage CernySparseCover
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {L s t u d J k : ℕ} {η : ℚ}

omit [DecidableEq Q] [Fintype X] in
theorem transfer (p : Core M ι π v) {w : List (Short α Q)}
    (hw : w.length * (Fintype.card Q + v.length) + s ≤ L)
    (S : Finset X) (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
    let A := S.image fun q => (machine M ι π).evalFrom q w
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Merges M s (ι x) (ι y) := by
  intro A x hx y hy ne hm
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [eval_expand M ι v π p.factor, eval_expand M ι v π p.factor] at hm
  exact indep a ha b hb (fun e => ne (by rw [e])) (hm.prepend _
    ((Nat.add_le_add_right (length_expand v w) _).trans hw))

set_option maxHeartbeats 800000 in
theorem family (f : Ready J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(resolution J)+2) (divisions (resolution J)) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (cal : Calm M ι v (2*(resolution J)+2) (divisions (resolution J)) L s t u d)
    (S : Finset X) (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y))
    (hp : 1/1000000000 ≤ (d:ℚ)/Fintype.card Q) :
    let r := 1/(Fintype.card Q:ℚ)
    let μ := mass r (univ : Finset X)
    let a := mass r S
    ∃ m : ℕ, 0 < m ∧ ∃ Z : Fin m → Finset X,
      (∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, x ≠ y → ¬ Merges M s (ι x) (ι y)) ∧
      (∀ i, a-μ/10^9 ≤ mass r (Z i)) ∧
      ∀ x, μ*frequency Z x ≤ (μ-(d:ℚ)/Fintype.card Q)/2+1/10^8 := by
  intro r μ a
  have hj := f.scale
  have jk : J ≤ 2*resolution J + 1 := by have := (switching hj).trans (coarse J); omega
  obtain ⟨data,pr,high,he⟩ := setup hj hn (coarse J) st p cal
  have one := one_step M ι π p.onto sc
  have sy := sync M ι π hsync
  let G := graph M ι s
  obtain ⟨τ,ε,j,scale,band⟩ := f.band (fun a => mass r (close r G a S))
    (fun _ _ h => mass_mono data.pos.le (close_mono _ _ h _))
    (fun _ => mass_nonneg data.pos.le _) (data.max _)
  have κ : 0 < lower := by norm_num [CernyOnset.lower,precision]
  have deg : lower ≤ (d:ℚ)/Fintype.card Q :=
    le_trans (by norm_num [CernyOnset.lower,precision]) hp
  let A := close r G (τ^4) S
  let T := S ∩ close r G (τ^2) A
  obtain ⟨m,hm,w,len,osc⟩ := smooth data.pos data.total
    (fun x => ⟨data.degree x,high x⟩) one (fun z => pr [z] (by simp)) data.error
    scale.power scale.precision scale.bounded (scale.costs he).1 scale.steps A
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F (i : Fin m) (x : X) := (machine M ι π).evalFrom x (w i)
  have keep (i) : Nearly G r _ (F i) := pr (w i) ((len i).trans jk)
  have wt (i : Fin m) : (w i).length * (Fintype.card Q + v.length) + s ≤ L := by
    have h := cal.width
    rw [show 2*resolution J+2-1 = 2*resolution J+1 by omega] at h
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((len i).trans jk)) _).trans
      (h.le.trans cal.inside)
  have ind (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : y ∉ G x := by
    intro edge
    obtain ⟨ne,h⟩ := mem_graph.mp edge
    exact indep _ hx _ hy ne.symm (h.mono (by have := cal.width; have := cal.inside; omega))
  refine ⟨m,hm,fun i => T.image (F i),?_,?_,?_⟩
  · intro i
    exact transfer p (wt i) T (fun _ hx _ hy =>
      indep _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1)
  · intro i
    have cut : a ≤ mass r T + τ^2 := retain data scale.pos S
    obtain ⟨_,te,_,td⟩ := scale.costs he
    have size : 1/1000000000 ≤ μ := hp.trans data.limit
    have shift := (keep i).loss T
    unfold error at td
    linarith only [cut,te,td,size,shift]
  · apply upper scale data κ deg _ (fun i => A.image (F i))
      (fun i x => point_lower scale data he κ deg (keep i) S x) _ osc
    intro i
    apply integral scale data high he κ deg
    apply sparse_size data f.tiny hp pr (Nat.le_add_left _ _) one sy
    apply sparse data high (keep i) (scale.costs he).2.2.1 scale.upper S A
      (independent scale.pos.le S ind) band
    exact close_mono r G (by
      linarith only [scale.pos,pow_le_of_le_one scale.pos.le
        (show τ ≤ 1 by linarith only [scale.unit]) (by decide : 4 ≠ 0)]) S

end CernyTrim
