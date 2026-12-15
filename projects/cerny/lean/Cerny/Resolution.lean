module

public import Cerny.Degree
public import Cerny.FibreTime
public import Cerny.Pollard
public import Cerny.Rates

/-!
# Merge-Graph Expansion on a Stable Image

Fix an image X preserved by short words and choose an interval of small degree growth.
Apply the Pollard-type inequality to all subsets at its left endpoint, combined with
the fiber excess-product bound on the same interval.
-/

@[expose] public section

namespace CernyResolution

open scoped Classical
open Finset CernyExpansion CernyLinkExtrema
open CernyIntervals CernyReturn CernyRanks CernyDegree CernyTransport CernyThreshold
open CernyBlockTransport

theorem norm_mass {X : Type*} (A : Finset X) (n : ℕ) :
    mass (1/(n:ℚ)) A = (A.card : ℚ)/n := by unfold mass; ring

def resolution (J : ℕ) := J^8 + parts ((1 / (J:ℚ))^2)

theorem coarse (J : ℕ) : J^8 ≤ resolution J := Nat.le_add_right _ _

variable {J K n m d D : ℕ}

theorem ratio (hn : 0 < n) (hm : m ≤ n) : 1 - (↑(n-m) : ℚ)/n = (m:ℚ)/n := by
  rw [Nat.cast_sub hm]
  field_simp
  ring

def spanTime (n J r : ℕ) := divisions (resolution J) * ((2*(resolution J)+2) * (n+r))

theorem resolution_pos (hj : 0 < J) : 0 < resolution J :=
  (show 0 < J^8 by positivity).trans_le (coarse J)

theorem span_large (hj : 0 < J) (n r : ℕ) : n + r ≤ spanTime n J r := by
  have pos := (resolution_pos (by omega : 0 < J)).trans_le (le_divisions _)
  exact (Nat.le_mul_of_pos_left _ (show 0 < 2*(resolution J)+2 by omega)).trans
    (Nat.le_mul_of_pos_left _ pos)

theorem err (hj : 100 ≤ J) (hn : J^3 ≤ n) (hk : J^8 ≤ K) :
    2*(1/(n:ℚ)) ≤ (1/(J:ℚ))^2 ∧
    (↑(n/divisions K):ℚ)/n ≤ 1/(J:ℚ) ∧
    100*(1/(n:ℚ)*(↑(2*(n/divisions K)):ℚ)) ≤ ((1/(J:ℚ))^2)^3 := by
  have jp : 0 < J := by omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have small : 2*J^2 ≤ n := by
    have h := Nat.mul_le_mul_right (J^2) (show 2 ≤ J by omega)
    exact h.trans (by rw [← pow_succ']; exact hn)
  have tiny : 200*J^6 ≤ K := by
    have h := Nat.mul_le_mul_right (J^6) (show 200 ≤ J^2 by nlinarith)
    exact h.trans (by rw [← pow_add]; exact hk)
  have kj : J ≤ K := by
    have h : J^1 ≤ J^8 := Nat.pow_le_pow_right jp (by decide)
    rw [pow_one] at h
    exact h.trans hk
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    exact_mod_cast small
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_left _ kj).trans (error_le K n)
  · have t := (Nat.mul_le_mul_left _ tiny).trans (error_le K n)
    have ht : (↑(n/divisions K):ℚ)*(200*(J:ℚ)^6) ≤ n := by exact_mod_cast t
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [ht]

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g : List α} {L s t u : ℕ}

omit [DecidableEq Q] [DecidableEq X] in
theorem degree_le (_p : Core M ι π v)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d) :
    d ≤ Fintype.card X := (cal.low (π M.start)).trans (card_le_univ _)

theorem setup (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (hk : J^8 ≤ K)
    (st : Stable M v (2*K+2) (divisions K) J)
    (p : Core M ι π v)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d) :
    let n := Fintype.card Q
    let D := n/divisions K
    let r := 1/(n:ℚ)
    let e := r * (↑(2*D) : ℚ)
    Data (graph M ι s) r ((d:ℚ)/n) e ((1/(J:ℚ))^2) 0 ∧
      Preserves (machine M ι π) (graph M ι s) r e K ∧
      (∀ x, mass r (graph M ι s x) ≤ (d:ℚ)/n + e) ∧ e ≤ 2*(1/(J:ℚ)) := by
  let n := Fintype.card Q
  let D := n/divisions K
  let δ := 1/(J:ℚ)
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have jp : 0 < J := by omega
  have mn := Fintype.card_le_of_surjective π p.onto
  have budget := cal.width
  rw [show 2*K+2-1 = 2*K+1 by omega] at budget
  have change (x : X) :
      (graph M ι u x).card ≤ (graph M ι s x).card + 2 * D :=
    (cal.high x).trans (Nat.add_le_add_right (cal.low x) _)
  have dp : 0 ≤ δ := by unfold δ; positivity
  have data : Data (graph M ι s) (1/(n:ℚ)) ((d:ℚ)/n) (1/(n:ℚ)*(↑(2*D):ℚ)) (δ^2) 0 := by
    obtain ⟨he,_,tiny⟩ := err hj hn hk
    refine ⟨by positivity,he,?_,sym _ _ _,?_,?_,le_rfl,by positivity,?_,by positivity,tiny⟩
    · rw [norm_mass,card_univ]
      exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr mn)
    · intro x
      rw [norm_mass]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cal.low x)) (by positivity)
    · rw [norm_mass,card_univ]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (degree_le p cal)) (by positivity)
    · have h1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast jp)
      nlinarith only [h1,dp]
  have keep := preserves M ι v π p.factor data.pos.le le_rfl budget.le
    (fun w hw => (st.core_rank p w (by
      have := Nat.mul_le_mul_right (Fintype.card Q + v.length)
        (show 2*K+1 ≤ 2*K+2 by omega)
      omega)).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _)) change
  refine ⟨data,keep,?_,?_⟩
  · intro x
    rw [norm_mass]
    have up := (card_le_card (graph_mono (M := M) (ι := ι) (x := x)
      (show s ≤ u by omega))).trans (cal.high x)
    have le := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr up)
      (show 0 ≤ (n:ℚ) by positivity)
    rw [Nat.cast_add, add_div] at le
    exact le.trans (by apply add_le_add le_rfl; rw [one_div,inv_mul_eq_div])
  · have le := (err hj hn hk).2.1
    rw [one_div,inv_mul_eq_div,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left le (by norm_num)

end CernyResolution
