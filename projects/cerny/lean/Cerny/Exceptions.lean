module

public import Cerny.SmoothCover
import Mathlib.Algebra.BigOperators.Field

/-!
# Counting While Excluding Frequently Co-occurring Pairs

If the sum of membership fractions across vertices exceeds 1, two vertices share a set.
Adding an error term bounds the size of sets of simultaneously merging vertices.
-/

@[expose] public section

namespace CernySparseCover

open Finset CernyExpansion CernyOscillation CernyCoverage

variable {I V : Type*} [Fintype I] [Nonempty I] [DecidableEq V] [Fintype V]
variable {B : I → Finset V} {G : V → Finset V} {r δ γ : ℚ} {S : Finset V}

omit [Nonempty I] [DecidableEq V] [Fintype V] in
private theorem exchange (H : Finset V) (u : I → V → ℚ) :
    avg (fun i => ∑ x ∈ H, u i x) = ∑ x ∈ H, avg (fun i => u i x) := by
  unfold avg
  rw [sum_comm,sum_div]

def together (B : I → Finset V) (x y : V) :=
  avg fun i => incidence (B i) x * incidence (B i) y

def avoid (B : I → Finset V) (G : V → Finset V) (γ : ℚ) (x : V) :=
  (G x).filter fun y => γ < together B x y

omit [Fintype V] in
theorem few (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (internal : ∀ i, ∀ x ∈ B i, mass r (G x ∩ B i) ≤ 3*δ) (x : V) :
    mass r (avoid B G γ x) * γ ≤ 3*δ := by
  let U := avoid B G γ x
  have rows (i : I) : r * ∑ y ∈ U, incidence (B i) x * incidence (B i) y ≤ 3*δ := by
    rw [← mul_sum]
    by_cases h : x ∈ B i
    · rw [show incidence (B i) x = 1 from ite_eq_left h,one_mul]
      have eq : r * ∑ y ∈ U, incidence (B i) y = mass r (U ∩ B i) := by
        simp [incidence,mass,sum_ite_mem]
      rw [eq]
      exact (mass_mono hr (inter_subset_inter (filter_subset _ _) (Subset.refl _))).trans
        (internal i x h)
    rw [show incidence (B i) x = 0 from ite_eq_right h,zero_mul,mul_zero]
    positivity
  have top := avg_upper rows
  rw [avg_mul_left,exchange U (fun i y => incidence (B i) x * incidence (B i) y)] at top
  have low : ∑ _y ∈ U, γ ≤ ∑ y ∈ U, together B x y :=
    sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
  rw [sum_const,nsmul_eq_mul] at low
  rw [mass,mul_assoc]
  exact (mul_le_mul_of_nonneg_left low hr).trans top

private def hits (A H : Finset V) : ℚ := if (A ∩ H).Nonempty then 1 else 0

omit [Fintype V] in
private theorem add (x : V) (H : Finset V) (A : Finset V) :
    hits A H + incidence A x ≤ hits A (insert x H) + ∑ y ∈ H, incidence A x * incidence A y := by
  have inc : hits A H ≤ hits A (insert x H) := by
    unfold hits
    split
    next h =>
      rw [ite_eq_left (h.mono (inter_subset_inter (Subset.refl _) (subset_insert _ _)))]
    split <;> norm_num
  have pos (y : V) : 0 ≤ incidence A x * incidence A y := by
    unfold incidence
    split_ifs <;> norm_num
  by_cases hx : x ∈ A
  · by_cases h : (A ∩ H).Nonempty
    · obtain ⟨y,hy⟩ := h
      have l := single_le_sum (f := fun y => incidence A x * incidence A y)
        (fun z _ => pos z) (mem_inter.mp hy).2
      rw [show incidence A x = 1 from ite_eq_left hx,
        show incidence A y = 1 from ite_eq_left (mem_inter.mp hy).1] at l
      rw [show incidence A x = 1 from ite_eq_left hx]
      linarith only [inc,l]
    have yes : (A ∩ insert x H).Nonempty := ⟨x,mem_inter.mpr ⟨hx,mem_insert_self _ _⟩⟩
    linarith only [sum_nonneg (s := H) fun z _ => pos z,
      show hits A H = 0 from ite_eq_right h,show hits A (insert x H) = 1 from ite_eq_left yes,
      show incidence A x = 1 from ite_eq_left hx]
  linarith only [inc,sum_nonneg (s := H) fun z _ => pos z,show incidence A x = 0 from ite_eq_right hx]

omit [Fintype V] [Nonempty I] in
private theorem count (hg : 0 ≤ γ) (H : Finset V)
    (low : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → together B x y ≤ γ) :
    ∑ x ∈ H, frequency B x ≤ avg (fun i => hits (B i) H) + H.card^2*γ := by
  induction H using Finset.induction_on with
  | empty => simp [hits,avg]
  | @insert x H hx ih =>
    have bound := avg_mono (fun i => add x H (B i))
    rw [avg_add,avg_add,exchange H (fun i y => incidence (B i) x * incidence (B i) y)] at bound
    have cost : ∑ y ∈ H, together B x y ≤ ∑ _y ∈ H, γ :=
      sum_le_sum fun y hy => low x (mem_insert_self _ _) y (mem_insert_of_mem hy)
        (fun e => hx (e.symm ▸ hy))
    rw [sum_const,nsmul_eq_mul] at cost
    have sub := ih fun a ha b hb => low a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [sum_insert hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    unfold together at cost
    unfold frequency at sub ⊢
    linarith only [bound,cost,sub,hg,mul_nonneg (Nat.cast_nonneg (α := ℚ) H.card) hg]

theorem prohibited (hr : 0 ≤ r) (tot : mass r (univ : Finset V) ≤ 1)
    (hd : 0 ≤ δ) (hg : 0 ≤ γ) (fam : Family r δ G S) :
    ∃ E : V → Finset V, (∀ x, mass r (E x)*γ ≤ 3*δ) ∧
      (∀ x y, y ∈ G x → x ∈ G y → y ∈ E x → x ∈ E y) ∧
      ∀ H : Finset V, (∀ x ∈ H, ∀ y ∈ H, x ≠ y → y ∈ G x ∧ y ∉ E x) →
        H.card*(mass r S-5*δ) ≤ mass r (univ : Finset V) + H.card^2*γ := by
  obtain ⟨n,hn,B,cover,internal⟩ := fam
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨avoid B G γ,few hr hd internal,?_,?_⟩
  · intro x y _ hxy h
    have eq : together B y x = together B x y := by
      unfold together
      simp_rw [mul_comm (incidence _ y)]
    exact mem_filter.mpr ⟨hxy,eq.symm ▸ (mem_filter.mp h).2⟩
  intro H ok
  have low (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) (ne : x ≠ y) :
      together B x y ≤ γ := by
    obtain ⟨adj,off⟩ := ok x hx y hy ne
    exact not_lt.mp fun h => off (mem_filter.mpr ⟨adj,h⟩)
  have h := count hg H low
  have u : avg (fun i => hits (B i) H) ≤ 1 := avg_upper fun i => by unfold hits; split <;> norm_num
  have a : ∑ _x ∈ H, (mass r S-5*δ) ≤
      ∑ x ∈ H, mass r (univ : Finset V)*frequency B x :=
    sum_le_sum fun x _ => sub_le_iff_le_add.mpr (cover x)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at a
  have pos := mass_nonneg hr (univ : Finset V)
  linarith only [a,mul_le_mul_of_nonneg_left h pos,mul_le_mul_of_nonneg_left u pos,
    mul_le_mul_of_nonneg_right tot (mul_nonneg (sq_nonneg (H.card:ℚ)) hg)]

end CernySparseCover
