module

public import Cerny.ContactOrbit
import Mathlib.Algebra.BigOperators.Field

/-!
# Constraints on a Vertex Set and Its Common Neighborhood

Measure the fraction of samples hitting at least one vertex of A. If the common neighborhood Z
of A is sufficiently large, one can pick a vertex from Z increasing this fraction.
Whenever Z has positive mass, the truncated intersection average yields an extra term.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernyCoverage CernyOnset

def seen (F A : Finset V) : ℚ := if (A ∩ F).Nonempty then 1 else 0

def hits (F : I → Finset V) (A : Finset V) := avg fun i => seen (F i) A

def Common (G : V → Finset V) (A Z : Finset V) := ∀ x ∈ A, Z ⊆ G x

structure Tests (G : V → Finset V) (r a : ℚ) (F : I → Finset V) : Prop where
  pos : 0 < r
  top : mass r (univ : Finset V) ≤ 1
  low : 1/10 ≤ a
  large : ∀ i, a ≤ mass r (F i) + tiny
  flat : Spread r a tiny F
  sparse : ∀ i, ∀ x ∈ F i, mass r (G x ∩ F i) ≤ 4*error
  contact : ∀ Z, Legal r a Z →
    t*mass r Z + mass r (univ : Finset V)*deficit r F Z ≤
      t*(mass r (univ : Finset V)+t-a+slack)

theorem Source.tests {τ η : ℚ} {k : ℕ} {S : Finset V}
    (s : Source M r p e τ η k J G S)
    (ready : Ready J) (hj : classes ≤ J) (big : 1/2 ≤ μ) (ha : 1/10 ≤ mass r S)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M) :
    ∃ n : ℕ, 0 < n ∧ ∃ F : Fin n → Finset V, Tests G r (mass r S) F := by
  obtain ⟨n,hn,W,len,h⟩ := s.sample ready big ha one
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have lim := limit_le ready.scale
  refine ⟨n,hn,_,h.pos,h.top,h.low,h.large,h.flat,?_,fun _ => s.bound ready hj one sync len h⟩
  exact fun i => s.sparse (s.pr (W i) (by have := len i; omega))

omit [Nonempty I] in
theorem Tests.row (h : Tests G r a F) (adj : Common G A Z)
    (i : I) (seen : (A ∩ F i).Nonempty) : mass r (Z ∩ F i) ≤ 4*error := by
  obtain ⟨x,hx⟩ := seen
  obtain ⟨u,v⟩ := mem_inter.mp hx
  exact (mass_mono h.pos.le (inter_subset_inter (adj x u) (Subset.refl _))).trans (h.sparse i x v)

theorem Tests.next (h : Tests G r a F) (adj : Common G A Z)
    (enough : 1/10^20 ≤ mass r Z) :
    ∃ z ∈ Z, μ*hits F A+a-1/10^9 ≤ μ*hits F (insert z A) := by
  have change (i : I) :
      mass r Z * seen (F i) A + mass r (Z ∩ F i) ≤
        r * (∑ z ∈ Z, seen (F i) (insert z A)) + 4*error := by
    by_cases hz : (A ∩ F i).Nonempty
    · have each (z : V) : seen (F i) (insert z A) = 1 := by
        unfold seen
        exact ite_eq_left (hz.mono (inter_subset_inter (subset_insert _ _) (Subset.refl _)))
      simp_rw [each,sum_const,nsmul_eq_mul,mul_one]
      rw [show seen (F i) A = 1 from ite_eq_left hz,mul_one]
      exact add_le_add le_rfl (h.row adj i hz)
    have each (z : V) : incidence (F i) z ≤ seen (F i) (insert z A) := by
      unfold incidence seen
      split
      · next j => rw [ite_eq_left (show (insert z A ∩ F i).Nonempty from
          ⟨z,mem_inter.mpr ⟨mem_insert_self _ _,j⟩⟩)]
      split <;> norm_num
    rw [show seen (F i) A = 0 from ite_eq_right hz,mul_zero,zero_add,← mass_incidence]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => each z) h.pos.le).trans
      (le_add_of_nonneg_right (by norm_num [error]))
  have cmp := avg_mono change
  rw [avg_add,avg_mul_left,avg_add,avg_mul_left,avg_const] at cmp
  have eq : avg (fun i => ∑ z ∈ Z, seen (F i) (insert z A)) = ∑ z ∈ Z, hits F (insert z A) := by
    unfold hits avg
    rw [sum_comm,sum_div]
  rw [eq] at cmp
  by_contra! bad
  have less := mul_le_mul_of_nonneg_left (sum_le_sum (s := Z) fun z hz => (bad z hz).le) h.pos.le
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_left_comm r,← mul_assoc r] at less
  change μ * (r * ∑ z ∈ Z, hits F (insert z A)) ≤ mass r Z * (μ*hits F A+a-1/10^9) at less
  have more := mul_le_mul_of_nonneg_left cmp (mass_nonneg h.pos.le (univ : Finset V))
  have flat := h.flat Z
  unfold error at more
  unfold tiny at flat
  unfold hits at *
  linarith only [less,more,flat,enough,h.top]

theorem Tests.cap (h : Tests G r a F) (adj : Common G A Z)
    (large : t ≤ mass r Z) (pos : 0 < μ*hits F A) :
    μ*hits F A + mass r Z + a ≤ μ + 11/10^6 := by
  have someHit : ∃ i, (A ∩ F i).Nonempty := by
    by_contra! empty
    have eq : hits F A = 0 := by
      simp [hits,seen,empty,avg]
    rw [eq,mul_zero] at pos
    exact pos.false
  obtain ⟨i,hi⟩ := someHit
  have size : mass r Z ≤ μ-a+t := by
    have l := h.large i
    have few := h.row adj i hi
    unfold tiny at l
    unfold error at few
    unfold t
    linarith only [l,few,mass_union r Z (F i),mass_mono h.pos.le (subset_univ (Z ∪ F i))]
  have each (i : I) : t*seen (F i) A ≤ miss r Z (F i)+4*error := by
    unfold seen miss
    split
    · next yes => linarith only [h.row adj i yes,le_max_right 0 (t-mass r (Z ∩ F i))]
    rw [mul_zero]
    exact add_nonneg (le_max_left _ _) (by norm_num [error])
  have lower : t*hits F A ≤ deficit r F Z + 4*error := by
    unfold hits
    rw [← avg_mul_left]
    exact avg_le_add each
  have q := mul_le_mul_of_nonneg_left lower (mass_nonneg h.pos.le (univ : Finset V))
  have b := h.contact Z ⟨large,size⟩
  unfold t error at q
  unfold t slack at b
  linarith only [q,b,h.top]

end CernyContact
