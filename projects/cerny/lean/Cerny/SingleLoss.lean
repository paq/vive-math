module

public import Cerny.Arc

/-!
# Cost of waiting for singleton fibers to shrink

The minimum rank ratio R and the fraction B of outputs with at least two
preimages satisfy R+B ≤ 1. From the singleton-fiber fraction R−B, each step
requires a decrease of at least p(2R−1). We first iterate this bound and then
add the decrease while R−B remains large; the iteration counts of the two
phases may be chosen independently.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

variable {G d p : ℚ} {i m : ℕ}

def sweep (p : ℚ) (i : ℕ) := 1/2+(1-2*p)^i/2+i/10^20

def spent (d p k : ℚ) (i m : ℕ) :=
  p*m*(k-3*d*(i+(m-1:ℚ)/2))-m/10^20

/-- Sufficient condition when specifying the two iteration counts. -/
def Trial (G d p k : ℚ) (i m : ℕ) : Prop :=
  0 ≤ d ∧ 0 ≤ p ∧ p ≤ 1/2 ∧ (i+m:ℚ)*d ≤ 1/6 ∧
  sweep p i - spent d p k i m + 1/10^16 < G
  deriving Decidable

theorem sweep_bound (init : R 0 ≤ 1) (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (step : ∀ i, R (i+1) ≤ (1-2*p)*R i+p+1/10^20) (i : ℕ) : R i ≤ sweep p i := by
  induction i with
  | zero => exact init.trans (by norm_num [sweep])
  | succ i ih =>
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-2*p by linarith)
    unfold sweep at h ⊢
    rw [Nat.cast_succ,pow_succ]
    linarith only [h,step i,mul_nonneg lo (Nat.cast_nonneg (α := ℚ) i)]

theorem spent_bound (non : 0 ≤ d)
    (step : ∀ j : ℕ, (j:ℚ)*d ≤ 1/6 →
      R (j+1) ≤ R j - p*(k-3*j*d) + 1/10^20)
    (h : (i+m:ℚ)*d ≤ 1/6) :
    R (i+m) ≤ R i - spent d p k i m := by
  induction m with
  | zero => simp [spent]
  | succ m ih =>
    rw [Nat.cast_succ] at h
    have paid : (i+m:ℚ)*d ≤ 1/6 := by linarith only [h,non]
    have lower := step (i+m) (by rw [Nat.cast_add]; exact paid)
    have up := ih paid
    unfold spent at up ⊢
    rw [Nat.cast_succ,← Nat.add_assoc i m 1]
    rw [Nat.cast_add] at lower
    linarith only [lower,up]

theorem Trial.reached (trial : Trial G d p k i m) (init : R 0 ≤ 1)
    (stay : G ≤ R (i+m)+1/10^16)
    (step : ∀ j, R (j+1) ≤ (1-2*p)*R j+p+1/10^20)
    (later : ¬Narrow D c k → ∀ j : ℕ, (j:ℚ)*d ≤ 1/6 →
      R (j+1) ≤ R j - p*(k-3*j*d) + 1/10^20) :
    Narrow D c k := by
  by_contra fail
  obtain ⟨non,lo,hi,dur,lt⟩ := trial
  linarith only [lt,stay,sweep_bound init lo hi step i,spent_bound non (later fail) dur]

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


variable {G k p : ℚ}

/-- Re-select the sequence of minimum ranks to match the word length. -/
theorem Scene.single_loss (f : Scene M ι π v J) (small : C ≤ 1/2) (dur : Durable M J g)
    (high : G ≤ (Rstar)) (budget : (ℓ:ℚ)/(N:ℚ)^2 ≤ a*tail C)
    (holes : Holes M ι e ℓ s (1/10^24))
    (deg : ∀ z, (1-C)*p ≤ mass e (graph M ι s z))
    (trial : Trial G a p k i m) :
    Narrow (Due M ι J) C k := by
  obtain ⟨F,path⟩ := CernyHoles.path M ι ℓ
  have hp := sub_pos.mpr f.lt
  have ha := trial.1
  have pn := trial.2.1
  have time := trial.2.2.2.1
  have len (j : ℕ) : (↑(j*ℓ):ℚ)/(N:ℚ)^2 ≤ (j*a)*tail C := by
    rw [Nat.cast_mul,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg j)
  have ok : (i+m)*ℓ ≤ N^2 := by
    have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
    have le : (↑((i+m)*ℓ):ℚ)/(N:ℚ)^2 ≤ 1 := by
      have pay : (↑(i+m):ℚ)*a ≤ 1 := by rw [Nat.cast_add]; linarith only [time]
      exact (len _).trans ((mul_le_of_le_one_left f.model.tail_pos.le pay).trans
        (sub_le_self _ (sq_nonneg C)))
    rw [div_le_one (by positivity)] at le
    exact_mod_cast le
  apply trial.reached (R := fun j => CernyHoles.size e F j / (1-C))
    ((div_le_one hp).mpr ((mass_mono (by positivity) (subset_univ _)).trans f.univ.le))
    (high.trans (f.stay dur small path ok))
  · intro j
    have drop := path.single (by positivity) f.univ hp holes deg j
    have sum := capacity (by positivity) f.univ (F j)
    field_simp
    unfold CernyHoles.size at *
    linarith only [drop,mul_le_mul_of_nonneg_left sum pn,small]
  intro fail j pay
  have drop := path.single (by positivity) f.univ hp holes deg j
  have low : (1-C)*(k-3*(j*a)) ≤ CernyHoles.size e F j - mass e (many (F j)) :=
    le_of_not_ge fun few => fail (f.narrow small (path.real j) (len j)
      (mul_nonneg (Nat.cast_nonneg _) ha) pay few)
  field_simp
  linarith only [drop,mul_le_mul_of_nonneg_left low pn,small]

end CernyWindows
