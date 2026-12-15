module

public import Cerny.HalfPrefix
public import Cerny.SceneModel

/-!
# Cost up to half rank and the remaining cost

When the defect c satisfies 1/3 ≤ c ≤ 1/2, we first reduce the rank to at most n/2 and then
use the merge graph degree. The leading coefficient attains its maximum 7/64 at c = 1/2.
-/

@[expose] public section

namespace CernyHalfPrefix

open CernyBudget CernyGreedy CernyWindows

variable {c : ℚ} {n m J l k : ℕ}

/-- Measures the first-half length in units of n³, absorbing lower-order terms into 4n². -/
theorem normalize (np : 0 < n) (mn : m ≤ n) (hi : defect n m ≤ 1/2)
    (jp : 0 < J) (very : 100000000 ≤ n) (short : J*l ≤ n^2)
    (bound : 16*k ≤ 16*n*l+n*(2*m-n+5)^2+16*n^2) :
    (k:ℚ) ≤ ((1/2-defect n m)^2/4 + 1/(J:ℚ) + 1/(2*10^7))*(n:ℚ)^3 := by
  have p : (0:ℚ) < n := by exact_mod_cast np
  have q : (0:ℚ) < J := by exact_mod_cast jp
  have eq := defect_eq np mn
  have two : n ≤ 2*m := by
    have le : (1:ℚ)/2 ≤ (m:ℚ)/n := by linarith only [hi,eq]
    rw [le_div_iff₀ p] at le
    exact_mod_cast (show (n:ℚ) ≤ 2*m by linarith only [le])
  have up : (m:ℚ) ≤ n := by exact_mod_cast mn
  have t : (100000000:ℚ) ≤ n := by exact_mod_cast very
  have a := Nat.cast_le (α := ℚ) |>.mpr bound
  push_cast at a
  rw [Nat.cast_sub two] at a
  push_cast at a
  have b : (n:ℚ)*l ≤ 1/(J:ℚ)*(n:ℚ)^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ q]
    have h : (J:ℚ)*l ≤ (n:ℚ)^2 := by exact_mod_cast short
    linarith only [mul_le_mul_of_nonneg_left h p.le]
  have c : (1/2-defect n m)^2/4*(n:ℚ)^3 = n*(2*(m:ℚ)-n)^2/16 := by
    rw [show (1:ℚ)/2-defect n m = m/(n:ℚ)-1/2 by linarith only [eq]]
    field_simp
    ring
  linarith only [a,b,c,mul_le_mul_of_nonneg_left up p.le,
    mul_le_mul_of_nonneg_right t (sq_nonneg (n:ℚ)),
    mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℚ) by linarith only [t]) p.le]

def cost (c : ℚ) := (1/2-c)^2/4 + c^2/4 + (1-c)*(1-c^2)/8

theorem factor (c : ℚ) :
    7/64 - cost c = (1-2*c)*(4*c^2+14*c-5)/64 := by unfold cost; ring

theorem maximum (lo : 1/3 ≤ c) (hi : c ≤ 1/2) :
    cost c + (1-2*c)/576 ≤ 7/64 := by
  have ge : 1/9 ≤ 4*c^2+14*c-5 := by
    linarith only [lo,pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/3) lo 2]
  linarith only [factor c,mul_le_mul_of_nonneg_left ge (show 0 ≤ 1-2*c by linarith only [hi])]

end CernyHalfPrefix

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


open CernyHalfPrefix

theorem Scene.half_price (f : Scene M ι π v J) (hi : C ≤ 1/2) :
    ResetBound M J (CernyHalfPrefix.cost C + 1/10^7) := by
  have jp : 0 < J := by have := f.ready.scale; omega
  have large : 100000000 ≤ N :=
    le_trans (by norm_num [precision] : 100000000 ≤ precision)
      (f.ready.fine.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans f.large))
  have np : 0 < N := by omega
  have mn := Fintype.card_le_of_surjective _ f.core.onto
  have short : J*v.length ≤ N^2 := (Nat.mul_le_mul_left J
    ((Nat.le_add_left v.length N).trans (span_large jp N v.length))).trans f.stable.bounded
  obtain ⟨z,low,pay⟩ := half f.reset (by omega) v
  rw [← f.core.card] at pay
  have early := CernyHalfPrefix.normalize np mn hi jp large short pay
  let r := 1/2/(1-C)
  have rp : 0 ≤ r := div_nonneg (by norm_num) (sub_pos.mpr f.lt).le
  have eq : (1-C)*r = 1/2 := mul_div_cancel₀ _ (sub_pos.mpr f.lt).ne'
  have init : start C r ≤ defect N (states M z).card := by
    have l : ((states M z).card:ℚ)/N ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm,one_mul]
      exact_mod_cast low
    unfold start
    linarith only [l,eq,defect_eq np (Finset.card_le_univ (states M z))]
  have area : Area (Due M ι J) e C r 0 (1/2) (1/8) :=
    (f.model.triangle le_rfl le_rfl (by norm_num)).le f.lt.le (by norm_num)
  obtain ⟨w,len,q,reset⟩ := after_prefix f.ready.scale f.stable f.core f.reset init
    (f.model.integrate rp area)
  refine ⟨w,?_,q,reset⟩
  apply (len.trans (add_le_add early le_rfl)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold total CernyHalfPrefix.cost tail
  rw [show (24:ℚ)/J = 24*(1/J) by ring,show (25:ℚ)/J = 25*(1/J) by ring]
  have key := congrArg (fun z => z*head C) eq
  unfold head at key ⊢
  linarith only [key]

theorem Scene.large_defect (f : Scene M ι π v J) (lo : 1/3 ≤ C) :
    ResetBound M J (7/64 + 1/10^7) := by
  rcases le_total (1/2:ℚ) C with big|hi
  · apply f.realize
    refine f.model.raw.le ((raw_anti big).trans ?_)
    norm_num [total,head,tail]
  obtain ⟨w,len,q,reset⟩ := f.half_price hi
  refine ⟨w,len.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),q,reset⟩
  linarith only [CernyHalfPrefix.maximum lo hi,hi]

end CernyWindows
