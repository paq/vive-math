module

public import Cerny.CliqueGrowth
public import Cerny.TimeShift

/-!
# Four-Clique Exclusion Cover and Two Time Scales

If an independent set exceeding 25.1% of the core survives to time 9/50, no exception-free
4-clique exists. Testing whether a third vertex merges at an intermediate time guarantees
near-avoidance of neighborhoods at one of two length-degree scales.
-/

@[expose] public section

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α}
variable {J n : ℕ} {x t : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))

private theorem middle_time (large : precision ≤ n) (T : ℕ) :
    (T:ℚ)/10^6-1/10^8 ≤ (↑(n^2*T/10^6 : ℕ):ℚ)/(n:ℚ)^2 ∧
    (↑(n^2*T/10^6 : ℕ):ℚ)/(n:ℚ)^2 ≤ (T:ℚ)/10^6 := by
  have np := lt_of_lt_of_le (by decide : 0 < precision) large
  have big : (10:ℚ)^8 ≤ (n:ℚ)^2 := by
    exact_mod_cast (show 10^8 ≤ n^2 by unfold precision at large; nlinarith)
  have lo : (n:ℚ)^2*T < 10^6*((↑(n^2*T/10^6 : ℕ):ℚ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (n^2*T) (show 0 < 10^6 by decide)
  have hi : (↑(n^2*T/10^6 : ℕ):ℚ)*10^6 ≤ (n:ℚ)^2*T := by
    exact_mod_cast Nat.div_mul_le_self (n^2*T) (10^6)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith only [lo, hi, big]

def TimesFit (U : ℚ) (T : ℕ) (a p b : ℚ) : Prop :=
  0 ≤ p ∧ 0 ≤ a ∧ 0 ≤ b ∧ b ≤ 3/400 ∧ (T:ℚ)/10^6 ≤ 1/100 ∧
    U^2/2+1/10^7+p/2 ≤ (T:ℚ)/10^6 ∧
    U^2/2+1/10^15 ≤ a*(1-U^2) ∧
    U^2/2+1/10^15+(T:ℚ)/10^6+1/10^18 ≤ b*(1-U^2)
  deriving Decidable

theorem Scene.quarter_window (f : Scene M ι π v J) {U a p₁ a₂ : ℚ} {T : ℕ}
    (cu : C ≤ U) (up : U ≤ 1/50) (fit : TimesFit U T a p₁ a₂)
    (due : Due M ι J x t) (late : 9/50 ≤ height C t) (big : (1-C)*(251/1000) < 1-x) :
    ∃ (ℓ s : ℕ) (r p : ℚ),
      (r = a ∧ p = p₁ ∨ r = a₂ ∧ p = 69/200) ∧
      (ℓ:ℚ)/(N:ℚ)^2 ≤ r*tail C ∧ Holes M ι e ℓ s (1/10^24) ∧
      ∀ z, (1-C)*p ≤ mass e (graph M ι s z) := by
  obtain ⟨pp,ap,bp,top,midMax,midLow,first,second⟩ := fit
  have small := cu.trans up
  obtain ⟨S, L, hs, _, ind, rfl, rfl⟩ := due
  change Apart M ι L S at ind
  let mid := N^2*T/10^6
  let b := E+mid+W
  have jp : 0 < J := by have := f.ready.scale; omega
  have np := jp.trans_le f.size
  have sq := pow_le_pow_left₀ f.model.pos cu 2
  have scaled := f.ready.fine.trans f.size
  obtain ⟨lo, hi⟩ := middle_time scaled T
  have bound : (E:ℚ)/(N:ℚ)^2 ≤ C^2/2 + 1/10^15 :=
    (bounds np scaled f.small (Fintype.card X)).2.2
  have short : (E:ℚ)/(N:ℚ)^2 ≤ a*tail C := by
    unfold tail
    linarith only [sq,bound,first,mul_le_mul_of_nonneg_left sq ap]
  have long : (b:ℚ)/(N:ℚ)^2 ≤ a₂*tail C := by
    unfold b mid tail
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
    linarith only [sq,bound,hi,f.small,second,mul_le_mul_of_nonneg_left sq bp]
  obtain ⟨s, t₁, u, d, cal, deg, _⟩ :=
    f.now hs ind (j := 0) (by norm_num : ((0:ℕ):ℚ)*delay C ≤ 9/50) late
  obtain ⟨s₂, t₂, u₂, d₂, later, deg₂, time⟩ :=
    f.past hs ind long (by linarith only [top] : a₂ ≤ 9/50) late
  have ml : mid ≤ L := by
    have paid := (le_div_iff₀ f.model.tail_pos).mp late
    unfold head tail at paid
    have le : (mid:ℚ)/(N:ℚ)^2 ≤ (L:ℚ)/(N:ℚ)^2 := by
      unfold mid
      linarith only [hi,midMax,paid,sq_nonneg C, show 0 ≤ 21/(J:ℚ) by positivity]
    rwa [div_le_div_iff_of_pos_right (by positivity), Nat.cast_le] at le
  obtain ⟨s₁, t₃, u₁, d₁, middle, deg₁⟩ :=
    f.stage hs (ind.earlier ml) (by linarith only [pp] : (0:ℚ) ≤ p₁/2) (by
      unfold tail mid
      linarith only [lo,sq,midLow,mul_nonneg (sq_nonneg C) pp])
  have high : lower ≤ (d:ℚ)/N := by
    norm_num [lower, precision]
    linarith only [small, deg]
  have fam := covered f.ready f.large f.stable f.core f.sc cal high S ind
  let l := (N-Fintype.card X)^2/2 + N^2/10^16
  obtain ⟨rl, early, _⟩ := bounds np scaled f.small (Fintype.card X)
  obtain ⟨s₀, t₀, u₀, d₀, first⟩ := f.window rl
  have travel : N+v.length ≤ W := span_large jp _ _
  have firstCost : s₀+N+v.length ≤ E := by
    have u₀ : s₀ ≤ l := ((Nat.le_add_left _ _).trans_eq first.width).trans first.inside
    change s₀+N+v.length ≤ l+W
    omega
  have middleCost : E+s₁+N+v.length ≤ b := by
    have m : s₁ ≤ mid := ((Nat.le_add_left _ _).trans_eq middle.width).trans middle.inside
    unfold b
    omega
  have lastCost : b+s₂ ≤ s := by
    have close : L ≤ s+W := cal.close
    omega
  have earlyDegree := f.dense first hs
    (ind.earlier (by change l ≤ L; have : l+W = E := rfl; omega)) early
  obtain ⟨data, _⟩ := setup f.ready.scale f.large (coarse J) f.stable f.core first
  obtain ⟨exc, row, symm, test⟩ :=
    CernySparseCover.prohibited data.pos.le data.total (by norm_num [error] : 0 ≤ error)
      (by norm_num [pairError] : 0 ≤ pairError) fam
  have large : mass e (Finset.univ : Finset X)+16*pairError < 4*(mass e S-5*error) := by
    rw [f.univ, f.mass_eq]
    unfold pairError error
    linarith only [big, small]
  have seed : 3*error < mass e (graph M ι s₀ (π M.start))*pairError := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (earlyDegree.trans (data.degree _)) (by norm_num [pairError] : 0 ≤ pairError))
    norm_num [error, lower, precision, pairError]
  have split := CernyCliqueGrowth.quarter f.core f.sc data.pos.le
    (by norm_num [error] : 0 ≤ error) (by norm_num [pairError] : 0 < pairError)
    row symm test large (by norm_num [error, pairError] : 9*error ≤ 1/10^24*pairError)
    seed firstCost middleCost lastCost
  rcases split with left | right
  · refine ⟨E, s₁, a, p₁, Or.inl ⟨rfl, rfl⟩, short, left, ?_⟩
    intro z
    rw [norm_mass]
    exact le_trans (by linarith only [deg₁] : (1-C)*p₁ ≤ (d₁:ℚ)/N)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (middle.low z)) (by positivity))
  · refine ⟨b, s₂, a₂, 69/200, Or.inr ⟨rfl, rfl⟩, long, right, ?_⟩
    intro z
    rw [norm_mass]
    exact le_trans (by linarith only [deg₂,mul_le_mul_of_nonneg_left top (sub_nonneg.mpr f.lt.le)] : (1-C)*(69/200) ≤ (d₂:ℚ)/N)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (later.low z)) (by positivity))

end CernyWindows
