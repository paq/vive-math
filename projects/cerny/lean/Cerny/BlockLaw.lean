module

public import Cerny.BlockDrift
import Mathlib.Tactic.FieldSimp

/-!
# Equivalence Between a Cardinality-Changing Distribution and Subcubic Reset Threshold

We require the expected number of starting states mapping to each state to equal 1,
and the preimage cardinality of every proper nonempty subset to change with probability at least 1/n.
A single distribution is chosen before the suffix word, with word length measured in expectation.
-/

@[expose] public section

namespace CernyBlockLaw

open Finset CernyRanks CernyReturn CernyProfile CernyOverlay CernyBlockDrift
open CernyFixedReduction CernyFixedDepth
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {P : Mix α} {k h : ℕ}
local notation "n" => Fintype.card Q

noncomputable def incoming (M : DFA α Q) (P : Mix α) (x : Q) :=
  P.mean (fun w => (size M w x:ℝ))

def Balanced (M : DFA α Q) (P : Mix α) := ∀ x, incoming M P x = 1

noncomputable def error (M : DFA α Q) (P : Mix α) :=
  ∑ x, |incoming M P x - 1|

omit [DecidableEq Q] in
theorem average (M : DFA α Q) (P : Mix α) (h : ℕ) (z : List α) :
    P.mean (drift M h z) =
      ∑ x, weight M h z x * (incoming M P x - 1) := by
  let f := weight M h z
  have d (w : List α) :
      drift M h z w = (∑ x, f x * (size M w x:ℝ)) + (-(∑ x, f x)) := by
    have eq (q : Q) : push M w (fun _ => 1) q = (size M w q:ℝ) := by simp [push,size]
    have pair : ∑ x, f x * (size M w x:ℝ) = ∑ x, f (M.evalFrom x w) := by
      simpa only [eq,mul_one,mul_comm] using pair_push M w (fun _ => 1) f
    rw [pair,drift_eq,sum_sub_distrib,sub_eq_add_neg]
  rw [funext d,Mix.add,Mix.const,← Mix.sum P univ (fun x w => f x * (size M w x:ℝ))]
  simp only [Mix.mul,f,incoming,mul_sub,mul_one,sum_sub_distrib]
  rw [sub_eq_add_neg]

omit [DecidableEq Q] in
theorem charge (M : DFA α Q) (P : Mix α) (h : ℕ) (z : List α) :
    -((h:ℝ)+1)*error M P ≤ P.mean (drift M h z) := by
  rw [average,error,mul_sum]
  apply sum_le_sum
  intro q _
  have small : weight M h z q ≤ (h:ℝ)+1 := by
    unfold weight
    exact_mod_cast min_le_right _ _
  have pos : 0 ≤ weight M h z q := by unfold weight; positivity
  have hi := mul_le_mul_of_nonneg_right small (abs_nonneg (incoming M P q - 1))
  have lo := mul_le_mul_of_nonneg_left (neg_le_abs (incoming M P q - 1)) pos
  linarith only [hi,lo]

theorem partial_rank (hk : 0 < k) (det : Detects M (2*k) P)
    (bias : 8*(k:ℝ)*(2*k+1)*error M P ≤ 1) :
    ∃ z : List α, (z.length:ℝ) ≤ (4*(k:ℝ)+1)*n*(4*k*P.length+1) ∧ k*rest M z ≤ n := by
  let L := ⌊4*(k:ℝ)*P.length⌋₊ + 1
  have lp : 0 ≤ P.length := sum_nonneg fun u hu =>
    mul_nonneg (P.pos u hu) (Nat.cast_nonneg _)
  have lk : 4*(k:ℝ)*P.length < L := by
    simpa only [L,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (4*(k:ℝ)*P.length)
  obtain ⟨z,l,stop⟩ := barrier M (2*k) L
  refine ⟨z,?_,?_⟩
  · have up : (L:ℝ) ≤ 4*k*P.length+1 := by
      simp only [L,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    have t : (z.length:ℝ) ≤ (2*(2*(k:ℝ))+1)*n*L := by exact_mod_cast l
    rw [show 2*(2*(k:ℝ))+1 = 4*(k:ℝ)+1 by ring] at t
    exact t.trans (mul_le_mul_of_nonneg_left up (by positivity))
  · by_contra! high
    have d := charge M P (2*k) z
    rw [Nat.cast_mul,Nat.cast_ofNat] at d
    have driftBound : -1 ≤ 8*(k:ℝ) * P.mean (drift M (2*k) z) := by
      linarith only [bias,mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 8*(k:ℝ))]
    have lower : 1 < 4*(k:ℝ)*P.mean (score M (2*k) z) := by
      unfold score
      rw [Mix.add,Mix.mul]
      linarith only [driftBound,det.count high]
    have upper : (L:ℝ)*P.mean (score M (2*k) z) ≤ P.length := by
      rw [← Mix.mul]
      exact P.mono stop
    linarith only [lk,mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 4*(k:ℝ)),
      mul_le_mul_of_nonneg_left lower.le (Nat.cast_nonneg (α := ℝ) L)]

/-- Take one reset word targeting each state, and place the remaining probability mass on the empty word. -/
theorem reset_law (sc : Strong α Q M) (large : 2 ≤ n)
    (u : List α) (p : Q) (sync : ∀ x, M.evalFrom x u = p) :
    ∃ P : Mix α, P.words.card ≤ n+1 ∧ Balanced M P ∧ Detects M n P ∧
      (n:ℝ)*P.length ≤ u.length + (n:ℝ) := by
  have reach (y : Q) : ∃ v : List α, v.length < n ∧ M.evalFrom p v = y := by
    obtain ⟨w,e⟩ := sc p y
    obtain ⟨v,l,ok⟩ := short_detect M {p} id (fun a => if a = y then 1 else 0)
      ⟨w, by simp [e]⟩
    exact ⟨v,l,by simpa using ok⟩
  choose v path last using reach
  let r (y : Q) := u ++ v y
  have endAt (x y : Q) : M.evalFrom x (r y) = y := by
    rw [show r y = u ++ v y from rfl,DFA.evalFrom_of_append,sync,last]
  have inj : Function.Injective r := by
    intro x y eq
    have t := endAt p x
    rw [eq,endAt] at t
    exact t.symm
  have ne (y : Q) : r y ≠ [] := by
    intro e
    have all : ∀ x, x = y := fun x => by simpa only [e,DFA.evalFrom_nil] using endAt x y
    have sub : (univ : Finset Q) ⊆ {y} := fun x _ => mem_singleton.mpr (all x)
    have one : n ≤ 1 := by simpa using card_le_card sub
    omega
  let W := insert [] (univ.image r)
  let prob (w : List α) := if w = [] then 1-1/(n:ℝ) else 1/(n:ℝ)^2
  have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0:ℝ) < n := by linarith
  have off : [] ∉ univ.image r := by simp [ne]
  have eval (f : List α → ℝ) : (∑ w ∈ W, prob w * f w) =
      (1-1/(n:ℝ))*f [] + (1/(n:ℝ)^2)*∑ y, f (r y) := by
    rw [show W = insert [] (univ.image r) from rfl,sum_insert off,sum_image inj.injOn]
    simp only [prob,↓reduceIte,ne, mul_sum]
  have law : ∑ w ∈ W, prob w = 1 := by
    have t := eval (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,card_univ] at t
    rw [t]
    field_simp
    ring
  let P : Mix α := ⟨W,prob,fun w _ => by
    unfold prob
    split
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le one_pos big |>.trans (by norm_num))
    · positivity, law⟩
  have mix : ∀ f : List α → ℝ, P.mean f =
      (1-1/(n:ℝ))*f [] + (1/(n:ℝ)^2)*∑ y, f (r y) := eval
  refine ⟨P,?_,?_,?_,?_⟩
  · change W.card ≤ _
    rw [show W = insert [] (univ.image r) from rfl,card_insert_of_notMem off,
      card_image_of_injective _ inj,card_univ]
  · intro x
    have idSize : size M [] x = 1 := by
      have eq : fiber M [] x = {x} := by ext y; simp [mem_fiber]
      simp [size,eq]
    have c (y : Q) : (size M (r y) x:ℝ) = if y = x then (n:ℝ) else 0 := by
      by_cases e : y = x <;> simp [size,fiber,endAt,e]
    rw [incoming,mix]
    simp only [c,idSize,Nat.cast_one,mul_one,sum_ite_eq',mem_univ,↓reduceIte]
    field_simp
    ring
  · rintro B non ⟨q,hq⟩ _
    have b : B.card < n := by
      rw [← card_univ]
      exact card_lt_card ⟨subset_univ _,fun sub => hq (sub (mem_univ _))⟩
    have changed (y : Q) : (CernyTrace.pre M univ B (r y)).card ≠ B.card := by
      have gt := card_pos.mpr non
      by_cases hy : y ∈ B <;> simp [CernyTrace.pre,endAt,hy,b.ne',gt.ne]
    rw [mix]
    have val (y : Q) : (if (CernyTrace.pre M univ B (r y)).card ≠ B.card then (1:ℝ) else 0) = 1 :=
      ite_eq_left (changed y)
    simp only [val,sum_const,card_univ,nsmul_eq_mul,mul_one]
    have idle : CernyTrace.pre M univ B [] = B := by ext; simp
    rw [idle]
    simp only [ne_eq,not_true_eq_false,↓reduceIte,mul_zero,zero_add]
    field_simp
    exact le_rfl
  · rw [Mix.length,mix,List.length_nil,Nat.cast_zero,mul_zero,zero_add]
    have time (y : Q) (_ : y ∈ univ) : ((r y).length:ℝ) ≤ u.length + (n:ℝ) := by
      unfold r
      rw [List.length_append]
      exact_mod_cast Nat.add_le_add_left (path y).le u.length
    have bound := sum_le_sum time
    rw [sum_const,card_univ,nsmul_eq_mul] at bound
    field_simp
    linarith only [bound]

/-- A single distribution handles all nontrivial subsets simultaneously. -/
def Shared : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      Strong α Q M → Sync M → N ≤ Fintype.card Q →
      ∃ P : Mix α, P.words.card ≤ Fintype.card Q + 1 ∧
        Balanced M P ∧ Detects M (Fintype.card Q) P ∧
        P.length ≤ ε * (Fintype.card Q:ℝ)^2

/-- The distribution may be rechosen after fixing k, allowing mean drift and testing only small subsets. -/
def Local : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      Strong α Q M → Sync M → N ≤ Fintype.card Q →
      ∃ P : Mix α, Detects M (2*k) P ∧
        8*(k:ℝ)*(2*k+1)*error M P ≤ 1 ∧
        P.length ≤ ε * (Fintype.card Q:ℝ)^2

private theorem absorb {ε x : ℝ} (pos : 0 < ε) (large : 1/ε < x) (one : 1 ≤ x) :
    1 ≤ ε*x^2 := by
  have a := (div_lt_iff₀ pos).mp large
  nlinarith only [a,mul_nonneg pos.le (mul_nonneg (sub_nonneg.mpr one) (zero_le_one.trans one))]

theorem necessary (sub : Subcubic All.{u,v}) : Shared.{u,v} := by
  intro ε pos
  obtain ⟨N,h⟩ := sub (ε/2) (by positivity)
  obtain ⟨K,b⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨max (max N K) 2,?_⟩
  intro α Q _ _ M sc hs big
  obtain ⟨nk,two⟩ := max_le_iff.mp big
  obtain ⟨lo,hi⟩ := max_le_iff.mp nk
  obtain ⟨w,l,x,s⟩ := h M trivial hs lo
  obtain ⟨P,r,p,d,c⟩ := reset_law sc two w x s
  refine ⟨P,r,p,d,?_⟩
  have one : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast (show 1 ≤ Fintype.card Q by omega)
  have sm := absorb (by positivity : 0 < ε/2) (b.trans_le (Nat.cast_le.mpr hi)) one
  have nz : 0 < (Fintype.card Q:ℝ) := by linarith only [one]
  apply le_of_mul_le_mul_left _ nz
  linarith only [c,l,mul_le_mul_of_nonneg_left sm nz.le]

theorem relax (test : Shared.{u,v}) : Local.{u,v} := by
  intro k _ ε pos
  obtain ⟨N,run⟩ := test ε pos
  refine ⟨N,?_⟩
  intro α Q _ _ M sc hs big
  obtain ⟨P,_,b,d,l⟩ := run M sc hs big
  exact ⟨P,fun B non out _ => d B non out (card_le_univ B),by simp [error,b _],l⟩

theorem sufficient (test : Local.{u,v}) : Subcubic All.{u,v} := by
  apply reduction
  apply fractional_iff.mp
  intro k hk η pos
  let ε := η / (4*(k:ℝ)+1)^2
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨N,run⟩ := test k hk ε p
  obtain ⟨K,b⟩ := exists_nat_gt (1/ε)
  refine ⟨max N K,?_⟩
  intro α Q _ _ M sc hs big
  obtain ⟨lo,hi⟩ := max_le_iff.mp big
  obtain ⟨P,d,a,l⟩ := run M sc hs lo
  obtain ⟨z,len,r⟩ := partial_rank hk d a
  refine ⟨z,len.trans ?_,r⟩
  have one : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨M.start⟩
  have sm := absorb p (b.trans_le (Nat.cast_le.mpr hi)) one
  calc
    _ ≤ (4*(k:ℝ)+1)*Fintype.card Q *
        (4*k*(ε*(Fintype.card Q:ℝ)^2)+ε*(Fintype.card Q:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left l (by positivity)) sm)
        (by positivity)
    _ = η*(Fintype.card Q:ℝ)^3 := by
      have e : ε*(4*(k:ℝ)+1)^2 = η := div_mul_cancel₀ _ (by positivity)
      linear_combination (Fintype.card Q:ℝ)^3 * e

theorem shared_iff : Shared.{u,v} ↔ Subcubic All.{u,v} :=
  ⟨fun h => sufficient (relax h), necessary⟩

theorem local_iff : Local.{u,v} ↔ Subcubic All.{u,v} :=
  ⟨sufficient,fun h => relax (necessary h)⟩

/-- When short words cannot reduce the rank sufficiently, we obtain a single suffix word
    valid against all words; conversely, that suffix word gives a lower bound on reset word length. -/
theorem obstacle (M : DFA α Q) (k L : ℕ)
    (slow : ∀ z : List α, z.length ≤ (4*k+1)*n*L → n < k*rest M z) :
    ∃ z : List α, z.length ≤ (4*k+1)*n*L ∧ n < k*rest M z ∧
      n < 2*k*(CernyBlockDrift.light M (2*k) z).card ∧
      ∀ w, (L:ℝ)*score M (2*k) z w ≤ (List.length w:ℝ) := by
  obtain ⟨z,l,all⟩ := barrier M (2*k) L
  rw [show 2*(2*k)+1 = 4*k+1 by omega] at l
  exact ⟨z,l,slow z l,many_light (slow z l),all⟩

theorem reset_lower (sc : Strong α Q M) {z : List α} {L : ℕ}
    (high : n < k * rest M z)
    (pay : ∀ w, (L:ℝ)*score M (2*k) z w ≤ (List.length w:ℝ))
    (u : List α) (p : Q) (sync : ∀ x, M.evalFrom x u = p) :
    L * n ≤ 2*k*(u.length + n) := by
  have large : 2 ≤ n := by
    have up : (states M z).card ≤ n := card_le_univ _
    by_contra! small
    have v : rest M z = 0 := by unfold rest; omega
    simp [v] at high
  obtain ⟨P,_,bal,det,fee⟩ := reset_law sc large u p sync
  have d : Detects M (2*k) P := fun B non out _ => det B non out (card_le_univ B)
  have lo : 1 < 2*(k:ℝ) * P.mean (score M (2*k) z) := by
    unfold score
    rw [Mix.add,Mix.mul,average]
    simp only [bal _,sub_self,mul_zero,sum_const_zero,add_zero]
    exact d.count high
  have hi : (L:ℝ) * P.mean (score M (2*k) z) ≤ P.length := by
    rw [← Mix.mul]
    exact P.mono pay
  have key : (L:ℝ) ≤ 2*k*P.length := by
    linarith only [mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α := ℝ) L),
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*(k:ℝ))]
  have last : (L:ℝ) * n ≤ 2*k*(u.length + (n:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_right key (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left fee (by positivity : 0 ≤ 2*(k:ℝ))]
  exact_mod_cast last

end CernyBlockLaw
