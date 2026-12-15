module

public import Cerny.PriceLimit

/-!
# Overlap of Forward Images and Preimages

Assign to each ordered pair within a preimage the reciprocal of that preimage's size.
Using two word distributions, evaluate the inner product between this weight and the
probability of co-occurring in the same forward image.
-/

@[expose] public section

namespace CernyOverlay

open Finset CernyRanks CernyScale CernyCommon CernyPriceIteration CernyPriceLimit
open scoped Classical

universe u v

variable {Q : Type v} [Fintype Q] [DecidableEq Q]
local notation "n" => Fintype.card Q

def block (S : Finset Q) (f : Q → Q) (p : Q) := S.filter fun x => f x = p

noncomputable def kernel (f : Q → Q) (x y : Q) : ℝ :=
  if x ≠ y ∧ f y = f x then ((block univ f (f x)).card:ℝ)⁻¹ else 0

noncomputable def inside (S : Finset Q) (f : Q → Q) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, kernel f x y

theorem row (S : Finset Q) (f : Q → Q) {x : Q} (hx : x ∈ S) :
    ∑ y ∈ S, kernel f x y =
      ((block S f (f x)).card - 1:ℝ) / (block univ f (f x)).card := by
  have hr : x ∈ block S f (f x) := mem_filter.mpr ⟨hx,rfl⟩
  have eq : S.filter (fun y => x ≠ y ∧ f y = f x) = (block S f (f x)).erase x := by
    ext y
    simp only [mem_filter,mem_erase,block]
    grind
  unfold kernel
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_erase_of_mem hr,
    Nat.cast_sub (card_pos.mpr ⟨_,hr⟩),Nat.cast_one,div_eq_mul_inv]

theorem decompose (S : Finset Q) (f : Q → Q) :
    inside S f = ∑ p ∈ S.image f,
      ((block S f p).card:ℝ) * (((block S f p).card:ℝ)-1) / (block univ f p).card := by
  have ht : ∀ x ∈ S, f x ∈ S.image f := fun _ h => mem_image_of_mem _ h
  unfold inside
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro p _
  calc
    _ = ∑ _x ∈ block S f p, (((block S f p).card:ℝ)-1) / (block univ f p).card := by
      apply sum_congr rfl
      intro x hx
      rw [row S f (mem_filter.mp hx).1,(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]

omit [Fintype Q] in
private theorem sum_minus (S : Finset Q) (f : Q → Q) :
    (∑ p ∈ S.image f, ((block S f p).card - 1:ℝ)) =
      (S.card:ℝ) - (S.image f).card := by
  have ht : ∀ x ∈ S, f x ∈ S.image f := fun _ h => mem_image_of_mem _ h
  have eq := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
  simpa [block,sum_sub_distrib] using congrArg (fun b : ℝ => b - (S.image f).card) eq

omit [Fintype Q] in
private theorem nonempty (S : Finset Q) (f : Q → Q) {p : Q} (h : p ∈ S.image f) :
    1 ≤ (block S f p).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem total (f : Q → Q) :
    inside univ f = (n:ℝ) - (univ.image f).card := by
  rw [decompose, ← card_univ, ← sum_minus]
  apply sum_congr rfl
  intro p h
  have hp : 0 < ((block univ f p).card:ℝ) := by exact_mod_cast nonempty _ _ h
  field_simp

theorem upper (S : Finset Q) (f : Q → Q) :
    inside S f ≤ (S.card:ℝ) - (S.image f).card := by
  rw [decompose, ← sum_minus]
  apply sum_le_sum
  intro p h
  have hp : (1:ℝ) ≤ (block S f p).card := by exact_mod_cast nonempty _ _ h
  have le : ((block S f p).card:ℝ) ≤ (block univ f p).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun x => f x = p) (subset_univ S))
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (block univ f p).card),mul_comm]
  exact mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hp)

variable {α : Type u} {M : DFA α Q} {v : List α} {q : ℕ}

/-- Uses the forward image Qvz and the preimages of the map yv, for arbitrary words z and y. -/
theorem meet (h : Opt M (2*q) v) (z y : List α) :
    (value M q:ℝ) + (n:ℝ)^2 * inside (states M (v++z)) (fun x => M.evalFrom x (y++v)) ≤
      value M (2*q) + (q:ℝ)*(z.length+y.length:ℝ) := by
  have major := upper (states M (v++z)) (fun x => M.evalFrom x (y++v))
  rw [states_append,show v++z++(y++v) = v++(z++y)++v by simp] at major
  have sub : (states M (v++z)).card ≤ (states M v).card := by
    rw [← states_append]
    exact run_le ..
  have high := loss h (z++y)
  have mono := value_mono M (Nat.le_mul_of_pos_left q (by decide : 0 < 2))
  have r : (states M (v++(z++y)++v)).card ≤ (states M v).card := by
    rw [← states_append]
    apply (run_le ..).trans
    rw [← states_append]
    exact run_le ..
  have real : (n:ℝ)^2 * ((states M v).card - ((states M (v++(z++y)++v)).card:ℝ)) ≤
      (value M (2*q):ℝ) - value M q + (q:ℝ)*(z.length+y.length:ℝ) := by
    rw [List.length_append] at high
    exact_mod_cast high
  have rs : ((states M (v++z)).card:ℝ) ≤ (states M v).card := by exact_mod_cast sub
  linarith only [real,mul_le_mul_of_nonneg_left (major.trans
    (sub_le_sub rs le_rfl)) (sq_nonneg (n:ℝ))]

/-- Finitely supported probability distribution on words; the alphabet need not be finite. -/
structure Mix (α : Type u) where
  words : Finset (List α)
  p : List α → ℝ
  pos : ∀ w ∈ words, 0 ≤ p w
  mass : ∑ w ∈ words, p w = 1

noncomputable def Mix.mean (P : Mix α) (f : List α → ℝ) : ℝ := ∑ w ∈ P.words, P.p w * f w

theorem Mix.mono (P : Mix α) {f g : List α → ℝ} (h : ∀ w, f w ≤ g w) :
    P.mean f ≤ P.mean g := sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w) (P.pos w hw)

theorem Mix.const (P : Mix α) (b : ℝ) : P.mean (fun _ => b) = b := by
  simp [mean,← sum_mul,P.mass]

theorem Mix.add (P : Mix α) (f g : List α → ℝ) :
    P.mean (fun w => f w + g w) = P.mean f + P.mean g := by
  simp [mean,mul_add,sum_add_distrib]

theorem Mix.mul (P : Mix α) (b : ℝ) (f : List α → ℝ) :
    P.mean (fun w => b * f w) = b * P.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem Mix.sum (P : Mix α) {β : Type*} (S : Finset β) (f : β → List α → ℝ) :
    ∑ x ∈ S, P.mean (f x) = P.mean (fun w => ∑ x ∈ S, f x w) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

noncomputable def Mix.length (P : Mix α) := P.mean fun w => w.length

def mark (S : Finset Q) (a b : Q) : ℝ := if a ∈ S ∧ b ∈ S then 1 else 0

variable (M v) (P R : Mix α)

noncomputable def front (a b : Q) := P.mean fun z => mark (states M (v++z)) a b
noncomputable def back (a b : Q) :=
  R.mean fun y => kernel (fun x => M.evalFrom x (y++v)) a b

/-- Unnormalized inner product; dividing by n gives the inner product of the two kernels on the unit square. -/
noncomputable def overlap :=
  ∑ a : Q, ∑ b : Q, front M v P a b * back M v R a b

theorem back_mass :
    ∑ a : Q, ∑ b : Q, back M v R a b =
      R.mean (fun y => (n:ℝ) - (states M (y++v)).card) := by
  simp_rw [back,Mix.sum]
  apply congrArg R.mean
  funext y
  exact total _

private theorem factor (a b : Q) :
    front M v P a b * back M v R a b = P.mean fun z => R.mean fun y =>
      mark (states M (v++z)) a b * kernel (fun x => M.evalFrom x (y++v)) a b := by
  simp_rw [Mix.mul]
  unfold front back
  rw [Mix.mean,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem product :
    overlap M v P R = P.mean fun z => R.mean fun y =>
      inside (states M (v++z)) (fun x => M.evalFrom x (y++v)) := by
  simp_rw [overlap,factor,Mix.sum]
  apply congrArg P.mean
  funext z
  apply congrArg R.mean
  funext y
  simp [inside,mark,ite_mul,ite_and]

variable {M v P R}

/-- The overlap yields a single-step improvement without assuming any relation between the two distributions. -/
theorem bound (h : Opt M (2*q) v) (P R : Mix α) :
    (value M q:ℝ) + (n:ℝ)^2 * overlap M v P R ≤
      value M (2*q) + (q:ℝ)*(P.length+R.length) := by
  have e := P.mono fun z => R.mono (meet h z)
  rw [product]
  simpa only [Mix.add,Mix.const,Mix.mul,Mix.length] using e

theorem signal (h : Opt M (2*q) v) {d A : ℝ}
    (rich : d*n ≤ overlap M v P R)
    (cheap : (q:ℝ)*(P.length + R.length) ≤ A*(n:ℝ)^2) :
    Signal M q d A := by
  rw [signal_iff]
  linarith only [bound h P R,cheap,mul_le_mul_of_nonneg_left rich (sq_nonneg (n:ℝ))]

attribute [local instance] Sample.inst Sample.eqQ

open Filter in
theorem valley {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}
    {a : ℕ → Sample.{u,v}} {f : ℕ → ℝ} (h : Limit F a f) {c : ℝ} (hc : 0 < c) (L : ℕ) :
    ∃ i, L ≤ i ∧ ∀ A : ℝ, ∀ᶠ k in atTop, ∀ v : List (a k).α,
      Opt (a k).M (2*2^i) v →
      ∀ P R : Mix (a k).α, (↑(2^i:ℕ):ℝ)*(P.length + R.length) ≤ A*((a k).size:ℝ)^2 →
        overlap (a k).M v P R < c/((i:ℝ)+1)*(a k).size := by
  obtain ⟨i,hi,lt⟩ := h.valley hc L
  refine ⟨i,hi,fun A => ?_⟩
  filter_upwards [h.no_signal lt A] with k none
  intro v hv P R cheap
  exact lt_of_not_ge fun high => none (signal hv high cheap)

end CernyOverlay
