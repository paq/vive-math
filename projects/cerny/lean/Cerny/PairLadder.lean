module

public import Cerny.PairDual

/-!
# Overlap Layers and Merge-Graph Degree

Start from vertices with small overlap with a fixed vertex. With per-step variation σ,
no edge jumps beyond layer i+1 from layer i; while enough complement remains,
each layer grows by nearly the minimum degree, applied to the shared-pair graph.
-/

@[expose] public section

namespace CernyPairCover

open Finset CernyExpansion CernyOscillation
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G E H : V → Finset V} {r δ γ a t R p z : ℚ}
variable {u : I → V → ℚ} {S : Finset V} {x y : V}

theorem Flow.levels (f : Flow M R) (b : Bounds H R 1000000 (z*10^12) (1/10^50))
    (pr : Preserves M H R (1/10^50) 1000000)
    (F : V → ℚ) {σ : ℚ} (non : 0 ≤ σ)
    (step : ∀ x y, y ∈ H x → F x ≤ F y + σ)
    (start : p*10^12 ≤ mass R (univ.filter fun y => F y ≤ t))
    (dense : 1/100000 ≤ p) (i : ℕ) (left : ∀ j : ℕ, j ≤ i →
      1 ≤ mass R (univ.filter fun y => F y ≤ t+(j:ℚ)*σ)ᶜ ∨
      p+(j:ℚ)*(z-2/10^5) ≤ 1-1/10^12) :
    (p+(i:ℚ)*(z-2/10^5))*10^12 ≤ mass R (univ.filter fun y => F y ≤ t+(i:ℚ)*σ) := by
  let A (j : ℕ) := univ.filter fun y => F y ≤ t+(j:ℚ)*σ
  have base : p*10^12 ≤ mass R (A 0) := by simpa [A] using start
  have big (j : ℕ) : 1 ≤ mass R (A j) := by
    have sub : A 0 ⊆ A j := by
      intro y hy
      simp only [A,mem_filter,Nat.cast_zero,zero_mul,add_zero] at hy ⊢
      exact ⟨hy.1,hy.2.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) non))⟩
    linarith only [base,dense,mass_mono f.pos.le sub]
  have total (A : Finset V) : mass R A + mass R Aᶜ = 10^12 := by
    rw [← f.total]
    unfold mass
    rw [← mul_add,← Nat.cast_add,card_add_card_compl,card_univ]
  have grow (j : ℕ) (le : j ≤ i) :
      (p+(j:ℚ)*(z-2/10^5))*10^12 ≤ mass R (A j) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have empty : links R H (A j) (A (j+1))ᶜ = 0 := by
        have none (y : V) (hy : y ∈ A j) : H y ∩ (A (j+1))ᶜ = ∅ := by
          apply eq_empty_of_forall_notMem
          intro v hv
          obtain ⟨edge,out⟩ := mem_inter.mp hv
          apply mem_compl.mp out
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          rw [Nat.cast_add,Nat.cast_one]
          linarith only [step v y ((b.sym y v).mp edge),(mem_filter.mp hy).2]
        unfold links
        rw [sum_eq_zero fun y hy => by rw [none y hy]; simp [mass],mul_zero]
      by_cases large : 1 ≤ mass R (A (j+1))ᶜ
      · have inc := expansion b pr f.one f.sync (big j) large empty
        norm_num at inc
        rw [Nat.cast_succ]
        linarith only [inc,total (A (j+1)),ih (by omega)]
      have reach := (left (j+1) le).resolve_left large
      linarith only [reach,total (A (j+1)),not_le.mp large]
  exact grow i le_rfl

private theorem ladder (f : Flow M R) (b : Bounds H R 1000000 (z*10^12) (1/10^50))
    (pr : Preserves M H R (1/10^50) 1000000)
    (F : V → ℚ) (x : V) {σ : ℚ} (non : 0 ≤ σ)
    (step : ∀ x y, y ∈ H x → F x ≤ F y + σ)
    (start : p*10^12 ≤ mass R (univ.filter fun y => F y ≤ t))
    (dense : 1/100000 ≤ p) (i : ℕ) (room : t+(i+1:ℚ)*σ < F x) :
    p + (i+1:ℚ)*(z-2/10^5) ≤ 1 := by
  let A (j : ℕ) := univ.filter fun y => F y ≤ t+(j:ℚ)*σ
  have left (j : ℕ) (le : j ≤ i) : z*10^12 ≤ mass R (A j)ᶜ := by
    apply (b.degree x).trans
    apply mass_mono f.pos.le
    intro y hy
    apply mem_compl.mpr
    intro mem
    linarith only [step x y hy,(mem_filter.mp mem).2,room,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr le) non]
  have total (A : Finset V) : mass R A + mass R Aᶜ = 10^12 := by
    rw [← f.total]
    unfold mass
    rw [← mul_add,← Nat.cast_add,card_add_card_compl,card_univ]
  have grow := f.levels b pr F non step start dense i (fun j le =>
    Or.inl ((by linarith only [b.dense] : (1:ℚ) ≤ z*10^12).trans (left j le)))
  change _ ≤ mass R (A i) at grow
  linarith only [grow,left i le_rfl,total (A i)]

theorem Pattern.ladder (h : Pattern M G r δ γ S u E) (f : Flow M R)
    (tiny : 0 ≤ δ) (small : δ ≤ 1/10^80) (ge : γ ≤ 1/10^12)
    (low : ∀ y, a ≤ overlap u y y) (cap : a ≤ 1/3)
    (start : p*10^12 ≤ mass R (G x \ E x)) (pd : 1/100000 ≤ p)
    (Z : Finset V) (many : z*10^12+1/10^64 ≤ mass R Z)
    (clique : ∀ w ∈ Z, Z ⊆ partners u (1/10^11) w)
    (zd : 2/100000 ≤ z) (zu : z ≤ 2/5) (i : ℕ) (room : 1/10^8+(i+1:ℚ)*(1-3*a+1/10^8) < a) :
    p+(i+1:ℚ)*(2*z-41/10^6) ≤ 1 := by
  obtain ⟨t,lo,hi,pr⟩ := stable_partners h f tiny small x
  have all (w : V) (hw : w ∈ Z) : Z ⊆ partners u t w :=
    (clique w hw).trans (partners_mono u (by linarith only [lo]) w)
  have deg := f.double pr (partners_symm u t) Z all (by linarith only [many] : z*10^12 ≤ mass R Z)
    (by linarith only [zd]) zu
  have b : Bounds (partners u t) R 1000000 ((2*z-21/10^6)*10^12) (1/10^50) :=
    ⟨f.pos,by norm_num,by norm_num [f.total], partners_symm u t,deg,by linarith only [zd],
      by norm_num,by norm_num,by norm_num⟩
  rw [show 2*z-41/10^6 = (2*z-21/10^6)-2/10^5 by ring]
  refine CernyPairCover.ladder f b pr (overlap u x) x (σ := 1-3*a+1/10^8)
    (t := 1/10^8) (by linarith only [cap]) ?_ ?_ pd i (room.trans_le (low x))
  · intro y w edge
    linarith only [h.step low edge x,hi]
  apply start.trans
  apply mass_mono f.pos.le
  intro y hy
  obtain ⟨adj,off⟩ := mem_sdiff.mp hy
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [h.edge x y adj off,small,ge]⟩

end CernyPairCover
