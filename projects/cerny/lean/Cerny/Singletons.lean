module

public import Cerny.TailRule

/-!
# Outputs with a single input

If the preimage of an output z is a single point, we can eliminate z by avoiding that point.
Prepend a neighborhood-avoiding word to a low-rank word. Averaging over all vertices
forces a rank decrease proportional to the fraction of singleton fibers.
-/

@[expose] public section

namespace CernyHoles

open Finset CernyExpansion CernyThreshold CernyTransport CernyManyInputs
open scoped Classical

variable {α Q X : Type*} [Fintype X] [DecidableEq X] {M : DFA α Q}
variable {ι : X → Q} {s ℓ i : ℕ} {F : ℕ → X → X} {r p m : ℚ}

theorem Path.single (h : Path M ι ℓ F) (hr : 0 ≤ r)
    (sz : mass r (univ : Finset X) = m) (mp : 0 < m)
    (avoid : Holes M ι r ℓ s (1/10^24))
    (degree : ∀ x, m*p ≤ mass r (graph M ι s x)) (i : ℕ) :
    p*(size r F i-mass r (many (F i))) ≤ size r F i-size r F (i+1)+1/10^24 := by
  obtain ⟨P,szP,only⟩ := inputs (F i)
  have eq : size r F i-mass r (many (F i)) = mass r P := by
    rw [sub_eq_iff_eq_add',size,mass,mass,mass,← mul_add,← Nat.cast_add,szP]
  rw [eq]
  have row (x : X) (_ : x ∈ univ) :
      mass r (graph M ι s x ∩ P) ≤ size r F i-size r F (i+1)+1/10^24 := by
    obtain ⟨b,real,small⟩ := avoid x
    let A := univ.image b
    have z : Realizes M ι ((i+1)*ℓ) (F i ∘ b) := by
      rw [Nat.succ_mul,Nat.add_comm]
      exact real.append (h.real i)
    have le := h.min (i+1) _ z
    rw [← image_image] at le
    have lost : size r F (i+1) + mass r (P \ A) ≤ size r F i := by
      unfold size mass
      rw [← mul_add,← Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        ((Nat.add_le_add_right le _).trans (only A))) hr
    let T := graph M ι s x ∩ P
    have sub : T \ A ⊆ P \ A := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
    have cap : mass r (T ∩ A) ≤ 1/10^24 :=
      (mass_mono hr (inter_subset_inter inter_subset_left (Subset.refl _))).trans small
    change mass r T ≤ _
    linarith only [lost,mass_mono hr sub,cap,mass_diff r T A]
  have le := links_upper hr univ P row
  rw [links_flip (sym M ι s),sz] at le
  have b := links_lower (G := graph M ι s) hr P univ
    (fun x _ => by rw [inter_univ]; exact degree x)
  apply le_of_mul_le_mul_left _ mp
  linarith only [b,le]

end CernyHoles

namespace CernyBudget

/-- Share k used in the second-half bound with the upper bound on preimages of size at least 2 used in the first half. -/
structure Inputs (D : ℚ → ℚ → Prop) (c d p : ℚ) (R : ℕ → ℚ) (l k : ℚ) : Prop where
  nonneg : 0 ≤ k
  upper : k ≤ 1/2
  saving : Saving D c l k
  step : ∀ i : ℕ, i*d ≤ l → R (i+1) ≤ (1-p)*R i + p*(k+i*d) + 1/10^20
  occupancy : ∀ i : ℕ, i*d ≤ l → ∀ x t, D x t → ∀ y, i*d ≤ y → y ≤ 1/6 →
    y ≤ height c t → 1-x ≤ (1-c)*(1/3+(3*(R i+k+i*d)-2)*(1/6-y)+1/10^8)

def Progress (D : ℚ → ℚ → Prop) (c d p : ℚ) (R : ℕ → ℚ) : Prop :=
  ∀ l, 0 ≤ l → ∃ k, Inputs D c d p R l k

end CernyBudget

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s t u d J L n m R T ℓ j i : ℕ} {x y c a b : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))

open CernySurvival CernyCutAverage
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

open CernyManyInputs

variable {F : ℕ → X → X}

local notation "RR" => fun j => size e F j / (1-C)


theorem Scene.seed (f : Scene M ι π v J) (small : C ≤ 1/2)
    (w : Witness (Due M ι J) C y) (hb : 0 ≤ b) (low : b ≤ 2*(y-delay C)) :
    ∃ s, Holes M ι e E s (1/10^24) ∧ ∀ z, (1-C)*b ≤ mass e (graph M ι s z) := by
  obtain ⟨_,_,⟨S,L,hs,_,ind,rfl,rfl⟩,late,big⟩ := w
  have le : ((1:ℕ):ℚ)*delay C ≤ y := by push_cast; linarith
  obtain ⟨s,t,u,d,cal,_,step⟩ := f.now hs ind le late
  obtain ⟨s',t',u',d',earlier,degree,time⟩ := f.then_window hs ind le late
  rw [one_mul] at step time
  rw [Nat.cast_one,one_mul] at degree
  have holes := f.avoid cal hs ind (by rw [f.univ,f.mass_eq]; linarith only [big,small]) step
  refine ⟨s-E,holes,?_⟩
  intro z
  have room : s' ≤ s-E := by have a : L ≤ s+W := cal.close; omega
  have l := (card_le_card (graph_mono (ι := ι) (M := M) (x := z) room))
  rw [norm_mass]
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((earlier.low z).trans l))
    (by positivity))
  linarith only [degree,mul_le_mul_of_nonneg_left low (sub_nonneg.mpr f.lt.le)]

theorem Scene.from_witness (f : Scene M ι π v J) (small : C ≤ 1/2)
    (h : Path M ι E F) (w : Witness (Due M ι J) C y)
    (hb : 0 ≤ b) (low : b ≤ 2*(y-delay C)) :
    Progress (Due M ι J) C (delay C) b (RR) := by
  obtain ⟨s,holes,deg⟩ := f.seed small w hb low
  intro l hl
  let d := delay C
  have hd : 0 < d := f.model.delay_pos
  have hp := sub_pos.mpr f.lt
  let B (i : ℕ) := mass e (many (F i))/(1-C)
  let I := range (⌊l/d⌋₊+1)
  have ok (j : ℕ) : j ∈ I ↔ (j:ℚ)*d ≤ l := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),le_div_iff₀ hd]
  have zero : 0 ∈ I := (ok _).mpr (by simpa)
  obtain ⟨j,hj,maximal⟩ := exists_max_image I (fun i => B i-i*d) ⟨0,zero⟩
  let k := B j-j*d
  have low (i : ℕ) (hi : i*d ≤ l) : B i ≤ k+i*d :=
    sub_le_iff_le_add.mp (maximal i ((ok i).mpr hi))
  have kp : 0 ≤ k := by
    have init : 0 ≤ B 0 := div_nonneg (mass_nonneg (by positivity) _) hp.le
    simpa using init.trans (low 0 (by simpa))
  have cap : k ≤ 1/2 := by
    have up : B j ≤ 1/2 := (div_le_iff₀ hp).mpr (by
      linarith only [many_half (by positivity) f.univ (F j)])
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le)).trans up
  refine ⟨k,kp,cap,?_,?_,?_⟩
  · apply f.saving small (h.real j) (f.step j)
      (mul_nonneg (Nat.cast_nonneg j) hd.le) ((ok j).mp hj) cap
    rw [show k+j*d = B j by unfold k; ring]
    exact (mul_div_cancel₀ _ hp.ne').le
  · intro i time
    have bound : mass e (many (F i)) ≤ (k+i*d)*(1-C) :=
      (div_le_iff₀ hp).mp (low i time)
    have step := h.single (by positivity) f.univ hp holes deg i
    field_simp
    unfold d at bound
    linarith only [step,mul_le_mul_of_nonneg_left bound hb,small]
  intro i time x t due u start top late
  have line := f.count_inputs h due start top late
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (low i time) (sub_nonneg.mpr top)) hp.le
  unfold B d at bound
  linarith only [line,bound]

end CernyWindows
