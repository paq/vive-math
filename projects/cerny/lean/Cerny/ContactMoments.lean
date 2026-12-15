module

public import Cerny.Contact

/-!
# Power Means for Truncated Intersection Sums

If a truncated intersection sum changes substantially on some set, the power means of
difference-set masses change on the same set. Concatenating the original and shifted sequences
decreases the total energy across finitely many exponents.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernyPositivePart

def moment (r : ℚ) (k : ℕ) (F : I → Finset V) (U : Finset V) :=
  avg (fun i => mass r (U \ F i)^k)

variable {n k : ℕ} [Nonempty (Fin n)] {L : Finset ℕ} {η : ℚ}

private theorem sandwich (hr : 0 < r) (top : μ ≤ 1) (m : ℕ) (A B : Finset V) :
    let val := 2*poly m ((t-mass r A+mass r (A \ B))/2)
    miss r A B ≤ val ∧ val ≤ miss r A B+2/((m:ℚ)+1) := by
  dsimp only
  have eq : t-mass r A+mass r (A \ B) = t-mass r (A ∩ B) := by
    linarith only [mass_diff r A B]
  rw [eq,miss]
  have u := (mass_mono hr.le (subset_univ (A ∩ B))).trans top
  have x := mass_nonneg hr.le (A ∩ B)
  have ap := approx m (x := (t-mass r (A ∩ B))/2) (by unfold t; linarith)
    (by unfold t; linarith)
  have hm : 2/((m:ℚ)+1) = 2*(1/((m:ℚ)+1)) := by ring
  rw [hm]
  rcases le_total 0 (t-mass r (A ∩ B)) with h|h
  · rw [max_eq_right h]
    simp only [max_eq_right (div_nonneg h (by norm_num : (0:ℚ) ≤ 2))] at ap
    constructor <;> linarith only [ap.1,ap.2.2]
  rw [max_eq_left h]
  rw [max_eq_left (by linarith : (t-mass r (A ∩ B))/2 ≤ 0)] at ap
  constructor <;> linarith only [ap.1,ap.2.2]

theorem clipped (hr : 0 < r) (top : μ ≤ 1) (A B : Fin n → Finset V)
    {m : ℕ} {b : ℚ} (ctrl : Control (Fin n) (fun a x => poly m ((a+x)/2)) k b)
    (pos : 0 < η) (err : 2/((m:ℚ)+1)+2*b*η+2*(1/(J:ℚ)) ≤ 1/10^70)
    (U : Finset V)
    (osc : ∀ j ∈ range (k+1), |moment r j A U - moment r j B U| ≤ η) :
    deficit r A U ≤ deficit r B U+1/10^70 := by
  let z (S : Fin n → Finset V) := fun i => mass r (U \ S i)
  let H (S : Fin n → Finset V) := fun i => poly m ((t-mass r U + z S i)/2)
  have lo : deficit r A U ≤ 2*avg (H A) := by
    rw [← avg_mul_left]
    exact avg_mono fun i => (sandwich hr top m U (A i)).1
  have up : 2*avg (H B) ≤ deficit r B U + 2/((m:ℚ)+1) := by
    rw [← avg_mul_left]
    exact avg_le_add fun i => (sandwich hr top m U (B i)).2
  have bound := ctrl.2 (t-mass r U)
    (by unfold t; linarith only [(mass_mono hr.le (subset_univ U)).trans top])
    (by unfold t; linarith only [mass_nonneg hr.le U])
    (z A) (z B) (fun _ => 1) (fun _ => 1) η pos.le (by
      intro j le
      simp only [Gap,mul_one]
      exact osc j (mem_range.mpr (Nat.lt_succ_of_le le)))
  simp only [Gap,mul_one] at bound
  have hb : avg (H A)-avg (H B) ≤ b*η := (le_abs_self _).trans bound
  linarith only [lo,up,hb,err,show 0 ≤ (1:ℚ)/J by positivity]

omit [Nonempty (Fin n)] in
private theorem join_drop (hr : 0 < r) (top : μ ≤ 1)
    (A B : Fin n → Finset V) (U : Finset V) (pos : 0 < η)
    (bad : η < |moment r k A U - moment r k B U|) :
    energy r k (Fin.append A B) + η^2/16 ≤ (energy r k A + energy r k B)/2 := by
  let C := box (k := k) U
  have unit : dot (r^k) C C ≤ 1 := by
    unfold C
    rw [dot_box]
    exact pow_le_one₀ (mass_nonneg hr.le _) ((mass_mono hr.le (subset_univ _)).trans top)
  have h : η < |dot (r^k) C (mix A) - dot (r^k) C (mix B)| := by
    unfold C
    rw [read_box,read_box]
    exact bad
  have line : mix (k := k) (Fin.append A B) =
      fun z => (mix A z+mix B z)/2 := funext fun z => avg_join A B (fun W => box Wᶜ z)
  unfold energy
  rcases lt_abs.mp h with gt|gt
  · have line' : mix (k := k) (Fin.append A B) =
        fun z => (mix B z+mix A z)/2 := by rw [line]; funext z; rw [add_comm (mix A z)]
    rw [line',add_comm (dot _ (mix A) (mix A))]
    exact midpoint (pow_nonneg hr.le k) pos.le _ _ C unit (by linarith)
  rw [line]
  exact midpoint (pow_nonneg hr.le k) pos.le _ _ C unit (by linarith)

theorem sum_drop (hr : 0 < r) (top : μ ≤ 1)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) (pos : 0 < η)
    (small : 100*(∑ j ∈ L, (j:ℚ))*e ≤ η^2)
    (A : Fin n → Finset V) (hk : k ∈ L) (U : Finset V)
    (bad : η < |moment r k (fun i => (A i).image f) U - moment r k A U|) :
    (∑ j ∈ L, energy r j (Fin.append A (fun i => (A i).image f))) + η^2/32 ≤
      ∑ j ∈ L, energy r j A := by
  let B := Fin.append A (fun i => (A i).image f)
  rw [abs_sub_comm] at bad
  have drop : energy r k B + η^2/16 ≤ _ := join_drop hr top _ _ U pos bad
  have inc := energy_image hr top pr he k A
  have u := sum_le_sum (s := L.erase k) fun j _ => energy_drift hr top pr he A j
  change (∑ j ∈ L.erase k, energy r j B) ≤ _ at u
  rw [sum_add_distrib,← sum_mul] at u
  have val := congrArg (fun a : ℚ => a * e)
    (add_sum_erase L (fun j : ℕ => (j:ℚ)) hk)
  have p := mul_nonneg (Nat.cast_nonneg (α := ℚ) k) he
  change (∑ j ∈ L, energy r j B) + _ ≤ _
  rw [← add_sum_erase _ _ hk,← add_sum_erase L (fun j => energy r j A) hk]
  linarith only [drop,inc,u,val,small,p,sq_nonneg η]

end CernyContact
