module

public import Cerny.Endpoints
public import Cerny.SingleLoss
public import Cerny.QuarterWindow

/-!
# Two timestamps when the defect is small

If independent sets cease to exceed 1/3 early enough, we bound the second-half area
using the drop from singleton fibers. If they still exceed 1/3 at time 21/2500,
we use 3-point merging; if they fall below 1/3 earlier, we use 4-point merging.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}


def Light (D : ℚ → ℚ → Prop) (c : ℚ) : Prop :=
  ∀ x t, D x t → 9/50 ≤ height c t → 1-x ≤ (1-c)*(251/1000)

theorem Model.corner_tail (f : Model D e c) (low : 0 ≤ k)
    (alt : Light D c ∨ Narrow D c k) :
    Area D e c r (1/6) (1/2) (1/18-rebate k+1/10^8) := by
  rcases alt with light|saving
  · have a := f.triangle (r := r) (by norm_num : (0:ℚ) ≤ 1/6)
      (by norm_num : (9:ℚ)/50 ≤ 1/2) (by norm_num)
    have b := f.line (r := r) (A := 251/1000) (B := 0) (by norm_num : (9:ℚ)/50 ≤ 249/1000)
      le_rfl (by norm_num) (fun x t _ due _ lt _ hi => by
        rw [zero_mul,sub_zero]
        exact light x t due (lt.le.trans hi))
    have d := f.triangle (r := r) (by norm_num : (0:ℚ) ≤ 249/1000) le_rfl (by norm_num)
    refine ((a.add b (by norm_num) (by norm_num)).add d
      (by norm_num) (by norm_num)).le f.lt.le ?_
    unfold rebate
    linarith only [low,min_le_left (233/10^5+7*k/8000) (256/10^5:ℚ)]
  exact f.narrow_area saving low

def Front (D : ℚ → ℚ → Prop) (e c g r A : ℚ) : Prop :=
  ∃ r', g ≤ r' ∧ 0 ≤ r' ∧ r' ≤ r ∧ Area D e c r' 0 (1/6) (1/18+A+1/10^8)

theorem Rule.front_gap (f : Rule D e c R) (none : ¬Witness D c u) (non : 0 ≤ r)
    (lo : 0 ≤ h) (hu : h ≤ u) (up : u ≤ 1/6) :
    Area D e c r 0 (1/6) (1/18+middle u-h*(1/2-r-h/2)+1/10^8) := by
  have a := f.toModel.front non lo hu (by linarith : u ≤ 1/2)
  have b := f.toModel.line (r := r) (A := 1/3+1/10^8) (B := 0) up le_rfl (by norm_num)
    (fun _ _ _ due _ lt _ hi => by rw [zero_mul,sub_zero]; exact f.gap none due (lt.le.trans hi))
  refine (a.add b (lo.trans hu) up).le f.lt.le ?_
  unfold middle
  linarith only [lo,hu]

theorem Rule.front_at (f : Rule D e c R) (small : g ≤ r) (none : ¬Witness D c u)
    {v A : ℚ} (non : 0 ≤ r) (hi : r ≤ v) (lo : 0 ≤ u) (up : u ≤ 1/6)
    (cost : (r-1/3)*u ≤ A) : Front D e c g v A := by
  refine ⟨_,small,non,hi,?_⟩
  apply (f.front_gap none non lo le_rfl up).le f.lt.le
  unfold middle
  linarith only [cost]

variable {A L U : ℚ}

theorem Front.finish (f : Model D e c) (first : Front D e c g r A)
    (low : 0 ≤ k) (alt : Light D c ∨ Narrow D c k)
    (left : 0 ≤ L) (lo : L ≤ c) (hi : c ≤ U)
    (cost : price L U r (1/9+A+2/10^8-rebate k) ≤ goal) : Covers D e c g goal := by
  obtain ⟨r',guard,non,le,front⟩ := first
  have tail := f.corner_tail (r := r') low alt
  have full := (front.add tail (by norm_num) (by norm_num)).le f.lt.le
    (show _ ≤ 1/9+A+2/10^8-rebate k by linarith)
  refine f.cover left lo hi guard non full (le_trans ?_ cost)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right le (by unfold head; positivity)) _)
    (sub_nonneg.mpr (lo.trans f.lt.le))

end CernyBudget

namespace CernyBudget.Corner
open CernyWindows

/-- Derive the first-stage word length and degree from the same time upper bound. -/
def firstDegree (U : ℚ) (T : ℕ) := 2*((T:ℚ)/10^6-U^2/2-1/10^7)

def secondLength (U : ℚ) (T : ℕ) := (U^2/2+(T:ℚ)/10^6+1/10^14)/tail U

def Four (G U k : ℚ) (T i m j n : ℕ) : Prop :=
  let a := delay U
  let p := firstDegree U T
  let b := secondLength U T
  TimesFit U T a p b ∧ Trial G a p k i m ∧ Trial G b (69/200) k j n
  deriving Decidable

def Three (U k : ℚ) (i m : ℕ) : Prop :=
  Trial (13/40) (delay U) (2*(21/2500-delay U)) k i m
  deriving Decidable

def Fits (P : ℚ → ℚ → Prop) (r A c : ℚ) : Prop :=
  ∃ L U k, 0 ≤ L ∧ L ≤ c ∧ c ≤ U ∧ U ≤ 1/50 ∧ 0 ≤ k ∧
    price L U r (1/9+A+2/10^8-rebate k) ≤ goal ∧ P U k

def First (G r A c : ℚ) := Fits (fun U k => ∃ T i m j n, Four G U k T i m j n) r A c
def Second (c : ℚ) := Fits (fun U k => ∃ i m, Three U k i m) (79/200) (491/500000) c

def val (x : ℕ) : ℚ := x/10^6

def Range (P : ℚ → Prop) (L U : ℕ) : Prop :=
  ∀ {c}, val L ≤ c → c ≤ val U → P c

theorem join {L M U : ℕ} {P : ℚ → Prop} (left : Range P L M) (right : Range P M U) :
    Range P L U := by
  intro c lo hi
  rcases le_total c (val M) with h|h
  · exact left lo h
  exact right h hi

theorem four (G r A : ℚ) (L U K T i m j n : ℕ)
    (ok : val U ≤ 1/50 ∧
      price (val L) (val U) r (1/9+A+2/10^8-rebate (val K)) ≤ goal ∧
      Four G (val U) (val K) T i m j n) : Range (First G r A) L U := by
  intro c lo hi
  exact ⟨_,_,_,by unfold val; positivity,lo,hi,ok.1,by unfold val; positivity,ok.2.1,
    T,i,m,j,n,ok.2.2⟩

theorem three (L U K i m : ℕ)
    (ok : val U ≤ 1/50 ∧
      price (val L) (val U) (79/200) (1/9+491/500000+2/10^8-rebate (val K)) ≤ goal ∧
      Three (val U) (val K) i m) : Range Second L U := by
  intro c lo hi
  exact ⟨_,_,_,by unfold val; positivity,lo,hi,ok.1,by unfold val; positivity,ok.2.1,
    i,m,ok.2.2⟩

end CernyBudget.Corner
