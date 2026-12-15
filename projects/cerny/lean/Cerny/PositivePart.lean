module

public import Cerny.Coverage

/-!
# Polynomials for Smoothing the Positive Part

For −1 ≤ x ≤ 1, define P₀(x)=(1+x)/2 and Pₖ₊₁(x)=Pₖ(x)(1+x−Pₖ(x)).
The uniform approximation error to the positive part is at most 1/(k+1).
Without expanding the polynomials, bound the average error from the accuracy of finitely many power means.
-/

@[expose] public section

namespace CernyPositivePart

open CernyOscillation

def poly : ℕ → ℚ → ℚ
  | 0, x => (1+x)/2
  | n+1, x => poly n x*(1+x-poly n x)

variable {x y a b c d e : ℚ}

theorem approx (n : ℕ) (lo : -1 ≤ x) (hi : x ≤ 1) :
    max 0 x ≤ poly n x ∧ poly n x ≤ (1+x)/2 ∧
    poly n x ≤ max 0 x + 1/((n:ℚ)+1) := by
  induction n with
  | zero =>
    rw [poly]
    rw [max_def,Nat.cast_zero,zero_add,div_one]
    split <;> exact ⟨by linarith,le_rfl,by linarith⟩
  | succ n ih =>
    obtain ⟨low,up,err⟩ := ih
    have ge := (le_max_left _ _).trans low
    have big := (le_max_right _ _).trans low
    have lt : poly n x ≤ 1 := by linarith
    have pn : 0 < (n:ℚ)+1 := by positivity
    have sq : (poly n x-max 0 x)^2 + max 0 x ≤ poly n x - poly (n+1) x + max 0 x := by
      rw [poly,max_def]
      split
      · linarith only [mul_nonneg (sub_nonneg.mpr big) (by assumption : 0 ≤ x)]
      · linarith only [mul_nonneg ge (show 0 ≤ -x by linarith)]
    refine ⟨?_,?_,?_⟩
    · rw [poly]
      exact max_le (mul_nonneg ge (by linarith))
        (by linarith only [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr lt)])
    · linarith only [sq,up,sq_nonneg (poly n x-max 0 x)]
    rw [Nat.cast_succ,show (n:ℚ)+1+1 = n+2 by ring]
    have n2 : 0 < (n:ℚ)+2 := by positivity
    have step := (le_div_iff₀ pn).mp (show poly n x-max 0 x ≤ 1/((n:ℚ)+1) by linarith)
    rw [← sub_le_iff_le_add',le_div_iff₀ n2]
    apply le_of_mul_le_mul_left _ n2
    linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg ((n:ℚ)+2)),
      mul_le_mul_of_nonneg_left step pn.le,low,
      sq_nonneg (((n:ℚ)+2)*(poly n x-max 0 x)-1)]

/-- The second argument is the variable, and the first argument is a parameter ranging over [−1,1]. -/
inductive Built : (ℚ → ℚ → ℚ) → Prop where
  | const (f : ℚ → ℚ) (h : ∀ x, -1 ≤ x → x ≤ 1 → |f x| ≤ 1) : Built (fun a _ => f a)
  | var : Built (fun _ x => x)
  | add {f g} (p : Built f) (q : Built g) : Built (fun a x => f a x+g a x)
  | mul {f g} (p : Built f) (q : Built g) : Built (fun a x => f a x*g a x)

theorem built (n : ℕ) : Built (fun a x => poly n ((a+x)/2)) := by
  have one := Built.const (fun _ => 1) (by intros; norm_num)
  have half := Built.const (fun _ => 1/2) (by intros; norm_num)
  have neg := Built.const (fun _ => -1) (by intros; norm_num)
  have arg : Built (fun a x => (a+x)/2) := by
    simp_rw [div_eq_mul_inv,← one_div]
    exact ((Built.const id (fun _ h e => abs_le.mpr ⟨h,e⟩)).add .var).mul half
  induction n with
  | zero =>
    convert (one.add arg).mul half using 1
    funext a x
    rw [poly]
    ring
  | succ n ih =>
    convert ih.mul ((one.add arg).add (neg.mul ih)) using 1
    funext a x
    rw [poly]
    ring

variable {I : Type*} [Fintype I] {f g : ℚ → ℚ → ℚ}

def Gap (u v : I → ℚ) := |avg u - avg v|

omit [Fintype I] in
theorem gap_add (a b c d : ℚ) : |a+b-(c+d)| ≤ |a-c|+|b-d| := by
  rw [show a+b-(c+d) = a-c+(b-d) by ring]
  exact abs_add_le _ _

def Control (I : Type*) [Fintype I] (f : ℚ → ℚ → ℚ) (k : ℕ) (B : ℚ) : Prop :=
  0 ≤ B ∧ ∀ a, -1 ≤ a → a ≤ 1 → ∀ (u v z w : I → ℚ) (ε : ℚ), 0 ≤ ε →
    (∀ j : ℕ, j ≤ k → Gap (fun i => u i ^ j * z i) (fun i => v i ^ j * w i) ≤ ε) →
      Gap (fun i => f a (u i) * z i) (fun i => f a (v i) * w i) ≤ B*ε

theorem Built.control (p : Built f) :
    ∃ k : ℕ, ∃ B : ℚ, ∀ n : ℕ, Control (Fin n) f k B := by
  induction p with
  | const g bound =>
    refine ⟨0,1,fun _ => ⟨zero_le_one,?_⟩⟩
    intro a ha hb u v z w ε _ h
    have l := h 0 le_rfl
    simp only [Gap,pow_zero,one_mul] at l
    rw [Gap,avg_mul_left,avg_mul_left,← mul_sub,abs_mul]
    exact mul_le_mul (bound a ha hb) l (abs_nonneg _) zero_le_one
  | var =>
    refine ⟨1,1,fun _ => ⟨zero_le_one,?_⟩⟩
    intro a ha hb u v z w ε _ h
    simpa using h 1 le_rfl
  | add p q ih ig =>
    obtain ⟨k,A,P⟩ := ih
    obtain ⟨l,B,Q⟩ := ig
    refine ⟨max k l,A+B,fun n => ⟨add_nonneg (P n).1 (Q n).1,?_⟩⟩
    intro a ha hb u v z w ε e h
    have b := (P n).2 a ha hb u v z w ε e (fun i hi => h _ (hi.trans (le_max_left _ _)))
    have c := (Q n).2 a ha hb u v z w ε e (fun i hi => h _ (hi.trans (le_max_right _ _)))
    simp only [Gap,add_mul,avg_add]
    exact (gap_add _ _ _ _).trans (add_le_add b c)
  | @mul f g p q ih ig =>
    obtain ⟨k,A,P⟩ := ih
    obtain ⟨l,B,Q⟩ := ig
    refine ⟨k+l,A*B,fun n => ⟨mul_nonneg (P n).1 (Q n).1,?_⟩⟩
    intro a ha hb u v z w ε e h
    simp only [mul_assoc]
    apply (P n).2 a ha hb u v _ _ _ (mul_nonneg (Q n).1 e)
    intro i hi
    simp only [mul_left_comm (u _ ^ i) (g _ _),mul_left_comm (v _ ^ i) (g _ _)]
    apply (Q n).2 a ha hb u v _ _ ε e
    intro j hj
    simpa only [add_comm i j,pow_add,mul_assoc] using h (i+j) (Nat.add_le_add hi hj)

end CernyPositivePart
