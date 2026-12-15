module

public import Cerny.BlockBasis

/-!
# Prepending words to change small preimages

For preimage cardinality a, we sum the squares of (h+1-a)₊. When a preimage
of cardinality at most h changes, the gap from the tangent is at least 1.
The change along the tangent is measured by a single scalar quantity.
The same distribution need not be used at every step.
-/

@[expose] public section

namespace CernyBlockDrift

open Finset CernyRanks CernyReturn CernyProfile CernyOverlay CernyRandomBlocks
open CernyFixedReduction CernyFixedDepth
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (h : ℕ) (z w : List α)

local notation "n" => Fintype.card Q

noncomputable def size (q : Q) := (fiber M z q).card

noncomputable def energy := ∑ q, (h+1-size M z q)^2

noncomputable def moved := univ.filter (fun q => size M z q ≤ h ∧ size M (w++z) q ≠ size M z q)

noncomputable def flow (q : Q) : ℝ :=
  ((min (size M z q) (h+1) : ℕ):ℝ) * ((size M (w++z) q:ℝ) - size M z q)

noncomputable def drift : ℝ := ∑ q, flow M h z w q

noncomputable def score : ℝ := (moved M h z w).card + 2 * drift M h z w

omit [DecidableEq Q] in
theorem mass : ∑ q, size M z q = n := by
  simpa [size,fiber] using sum_fiberwise univ (fun x => M.evalFrom x z) (fun _ => (1:ℕ))

omit [DecidableEq Q] in
theorem cap : energy M h z ≤ n * (h+1)^2 := by
  calc
    _ ≤ ∑ _q : Q, (h+1)^2 := sum_le_sum fun q _ => Nat.pow_le_pow_left (Nat.sub_le ..) _
    _ = _ := by simp

omit [DecidableEq Q] in
theorem start : energy M h [] = n * h^2 := by
  have e (q : Q) : fiber M [] q = {q} := by ext; simp [mem_fiber]
  simp [energy,size,e]

private theorem point (a b : ℕ) :
    (if a ≤ h ∧ b ≠ a then (1:ℝ) else 0) + 2 * ((min a (h+1):ℕ):ℝ) * ((b:ℝ)-a) ≤
    ((h+1-b:ℕ):ℝ)^2 - ((h+1-a:ℕ):ℝ)^2 + 2 * ((h:ℝ)+1) * ((b:ℝ)-a) := by
  by_cases short : a ≤ h
  · rw [min_eq_left (by omega),Nat.cast_sub (by omega : a ≤ h+1),Nat.cast_add,Nat.cast_one]
    by_cases low : b ≤ h+1
    · rw [Nat.cast_sub low,Nat.cast_add,Nat.cast_one]
      by_cases e : b = a
      · subst b; simp
      · rw [ite_eq_left ⟨short,e⟩]
        rcases lt_or_gt_of_ne e with l | l
        · have p : (b:ℝ)+1 ≤ a := by exact_mod_cast l
          nlinarith [sq_nonneg ((a:ℝ)-b-1)]
        · have p : (a:ℝ)+1 ≤ b := by exact_mod_cast l
          nlinarith [sq_nonneg ((b:ℝ)-a-1)]
    · rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ b),Nat.cast_zero,ite_eq_left ⟨short,by omega⟩]
      have p : (a:ℝ) ≤ h := by exact_mod_cast short
      have l : (h:ℝ)+1 ≤ b := by exact_mod_cast (show h+1 ≤ b by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr p),sq_nonneg ((h:ℝ)-a)]
  · rw [min_eq_right (by omega : h+1 ≤ a),Nat.sub_eq_zero_of_le (by omega : h+1 ≤ a),
      Nat.cast_zero,Nat.cast_add,Nat.cast_one,ite_eq_right (fun H => short H.1)]
    linarith only [sq_nonneg (((h+1-b):ℕ):ℝ)]

omit [DecidableEq Q] in
theorem change : score M h z w ≤ (energy M h (w++z):ℝ) - energy M h z := by
  have t := sum_le_sum (s := univ) (fun q _ => point h (size M z q) (size M (w++z) q))
  have massR (u : List α) : ∑ q, (size M u q:ℝ) = n := by exact_mod_cast mass M u
  simp only [sum_add_distrib,sum_sub_distrib,sum_boole,mul_assoc,← mul_sum,massR,
    sub_self,mul_zero,add_zero] at t
  unfold score moved drift flow energy
  simp only [Nat.cast_sum,Nat.cast_pow]
  exact t

def Improves (L : ℕ) := ∃ P : Mix α, P.length < (L:ℝ) * P.mean (score M h z)

variable {M h z w} {L k : ℕ}

omit [DecidableEq Q] in
theorem Improves.step (ok : Improves M h z L) :
    ∃ w : List α, w.length + L * energy M h z < L * energy M h (w++z) := by
  obtain ⟨P,l⟩ := ok
  by_contra! bad
  apply not_le.mpr l
  rw [← Mix.mul]
  apply P.mono
  intro u
  refine (mul_le_mul_of_nonneg_left (change M h z u) (Nat.cast_nonneg L)).trans ?_
  have atU : (L:ℝ) * energy M h (u++z) ≤ (u.length:ℝ) + (L:ℝ) * energy M h z := by
    exact_mod_cast bad u
  linarith only [atU]

omit [DecidableEq Q] in
theorem barrier (M : DFA α Q) (h L : ℕ) :
    ∃ z : List α, z.length ≤ (2*h+1)*n*L ∧
      ∀ w, (L:ℝ) * score M h z w ≤ (List.length w:ℝ) := by
  let fee (v : List α) := v.length + L * (n * (h+1)^2 - energy M h v)
  have ex : ∃ d, ∃ v, fee v = d := ⟨_,[],rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  have low (u : List α) : fee z ≤ fee u := by rw [eq]; exact Nat.find_min' ex ⟨u,rfl⟩
  have ini := low []
  simp only [fee,start,List.length_nil,zero_add] at ini
  have delta : n * (h+1)^2 - n*h^2 = (2*h+1)*n := by
    rw [show n*(h+1)^2 = (2*h+1)*n + n*h^2 by ring,Nat.add_sub_cancel]
  rw [delta,mul_comm L ((2*h+1)*n)] at ini
  refine ⟨z,(Nat.le_add_right ..).trans ini,?_⟩
  intro w
  have cost := low (w++z)
  simp only [fee,List.length_append,Nat.mul_sub] at cost
  have saved : L * energy M h (w++z) ≤ w.length + L * energy M h z := by
    have a := Nat.mul_le_mul_left L (cap M h z)
    have b := Nat.mul_le_mul_left L (cap M h (w++z))
    omega
  refine (mul_le_mul_of_nonneg_left (change M h z w) (Nat.cast_nonneg L)).trans ?_
  have r : (L:ℝ) * energy M h (w++z) ≤ (w.length:ℝ) + (L:ℝ) * energy M h z := by
    exact_mod_cast saved
  linarith only [r]

theorem compress (M : DFA α Q) (h k L : ℕ)
    (ok : ∀ z : List α, z.length ≤ (2*h+1)*n*L → n < k*rest M z → Improves M h z L) :
    ∃ z : List α, z.length ≤ (2*h+1)*n*L ∧ k*rest M z ≤ n := by
  obtain ⟨z,l,ban⟩ := barrier M h L
  refine ⟨z,l,?_⟩
  by_contra! high
  obtain ⟨P,good⟩ := ok z l high
  exact not_le.mpr good (by rw [← Mix.mul]; exact P.mono ban)

noncomputable def light (M : DFA α Q) (h : ℕ) (z : List α) :=
  (states M z).filter fun q => size M z q ≤ h

theorem many_light (high : n < k * rest M z) :
    n < 2*k*(light M (2*k) z).card := by
  let T := (states M z).filter fun q => ¬ size M z q ≤ 2*k
  have split : (light M (2*k) z).card + T.card = (states M z).card :=
    card_filter_add_card_filter_not _
  have large : T.card * (2*k) ≤ n := calc
    _ = ∑ _q ∈ T, 2*k := by simp
    _ ≤ ∑ q ∈ T, size M z q :=
      sum_le_sum (fun q hq => le_of_lt (not_le.mp (mem_filter.mp hq).2))
    _ ≤ ∑ q, size M z q := sum_le_sum_of_subset (subset_univ T)
    _ = _ := mass M z
  have b := high.trans_le (Nat.mul_le_mul_left k (Nat.sub_le (states M z).card 1))
  rw [← split] at b
  linarith only [large,b]

theorem pre_eq (M : DFA α Q) (w z : List α) (q : Q) :
    CernyTrace.pre M univ (fiber M z q) w = fiber M (w++z) q := by
  classical
  ext x
  simp [mem_fiber,DFA.evalFrom_of_append]

theorem proper (high : n < k * rest M z) {q : Q} (hq : q ∈ states M z) :
    (fiber M z q).Nonempty ∧ ∃ x, x ∉ fiber M z q := by
  obtain ⟨x,_,e⟩ := mem_image.mp hq
  refine ⟨⟨x,(mem_fiber M).mpr e⟩,?_⟩
  by_contra! full
  have le : (states M z).card ≤ 1 := by
    suffices states M z ⊆ {q} by simpa using card_le_card this
    intro p hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    exact mem_singleton.mpr ((mem_fiber M).mp (full y))
  simp [rest,Nat.sub_eq_zero_of_le le] at high

/-- Specify the probability of change only for subsets of cardinality at most h. -/
def Detects (M : DFA α Q) (h : ℕ) (P : Mix α) :=
  ∀ B : Finset Q, B.Nonempty → (∃ q, q ∉ B) → B.card ≤ h →
    1/(n:ℝ) ≤ P.mean fun w =>
      if (CernyTrace.pre M univ B w).card ≠ B.card then 1 else 0

theorem Detects.count {P : Mix α} (law : Detects M (2*k) P) (high : n < k * rest M z) :
    1 < (2*(k:ℝ)) * P.mean (fun w => (moved M (2*k) z w).card) := by
  let T := light M (2*k) z
  let ev (q : Q) (w : List α) : ℝ := if size M (w++z) q ≠ size M z q then 1 else 0
  have each (q : Q) (hq : q ∈ T) : 1/(n:ℝ) ≤ P.mean (ev q) := by
    obtain ⟨non,out⟩ := proper high (mem_filter.mp hq).1
    simpa only [ev,size,pre_eq] using! law _ non out (mem_filter.mp hq).2
  have count (w : List α) : ∑ q ∈ T, ev q w ≤ ((moved M (2*k) z w).card:ℝ) := by
    simp only [ev,sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨qt,diff⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp qt).2,diff⟩
  have lo := sum_le_sum (s := T) each
  rw [sum_const,nsmul_eq_mul,Mix.sum P T ev] at lo
  have m := lo.trans (P.mono count)
  have pos : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨M.start⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*(k:ℝ)))
  have c : (n:ℝ) < 2*(k:ℝ)*T.card := by exact_mod_cast many_light high
  field_simp
  exact c

/-- A single distribution yields a constant number of changes for any high-rank suffix word. -/
theorem changes (hs : Sync M) (sc : Strong α Q M) :
    ∃ P : Mix α, P.words.card ≤ n ∧ Short P (n-1) ∧
      ∀ (k : ℕ) (z : List α), n < k * rest M z →
        1 < (2*(k:ℝ)) * P.mean (fun w => (moved M (2*k) z w).card) := by
  obtain ⟨P,b,s,law⟩ := CernyBlockBasis.sizes hs sc
  exact ⟨P,b,s,fun _ _ h => Detects.count (fun B x y _ => law B x y) h⟩

omit [DecidableEq Q] in
/-- Even with only a constant number of changes, it suffices to bound the expected negative drift. -/
theorem improves_of_mean {P : Mix α} {B : ℕ} (hk : 0 < k)
    (l : P.length ≤ (B:ℝ)) (b : 1 < 2*(k:ℝ) * P.mean (fun w => (moved M h z w).card))
    (d : -1 ≤ 8*(k:ℝ) * P.mean (drift M h z)) :
    Improves M h z (4*k*B+1) := by
  have e : 1 < 4*(k:ℝ)*P.mean (score M h z) := by
    unfold score
    rw [Mix.add,Mix.mul]
    linarith only [b,d]
  have p : 0 < P.mean (score M h z) := pos_of_mul_pos_right (by linarith only [e] :
    0 < 4*(k:ℝ)*P.mean (score M h z)) (by positivity)
  refine ⟨P,l.trans_lt ?_⟩
  push_cast
  linarith only [p,mul_le_mul_of_nonneg_left e.le (Nat.cast_nonneg (α := ℝ) B)]

/-- The distribution may be chosen anew for each high-rank suffix word; the length bound is imposed only on the expectation. -/
theorem from_mean (M : DFA α Q) (k B : ℕ) (hk : 0 < k)
    (choose : ∀ z : List α, z.length ≤ (4*k+1)*n*(4*k*B+1) → n < k*rest M z →
      ∃ P : Mix α, P.length ≤ (B:ℝ) ∧
        1 < 2*(k:ℝ) * P.mean (fun w => (moved M (2*k) z w).card) ∧
        -1 ≤ 8*(k:ℝ) * P.mean (drift M (2*k) z)) :
    ∃ z : List α, z.length ≤ (4*k+1)*n*(4*k*B+1) ∧ k*rest M z ≤ n := by
  have eq : 2*(2*k)+1 = 4*k+1 := by omega
  rw [← eq]
  apply compress M (2*k)
  intro v l high
  rw [eq] at l
  obtain ⟨P,l,b,d⟩ := choose v l high
  exact improves_of_mean hk l b d

/-- If the linear length coefficient is finite for every k, then the reset threshold is subcubic for all automata. -/
theorem subcubic (hyp : ∀ k : ℕ, 0 < k → ∃ A N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      Strong α Q M → Sync M → N ≤ Fintype.card Q →
      ∀ z : List α, z.length ≤ (4*k+1)*(Fintype.card Q)*(4*k*(A*Fintype.card Q)+1) →
        Fintype.card Q < k * rest M z → ∃ P : Mix α, P.length ≤ ((A*Fintype.card Q:ℕ):ℝ) ∧
          1 < 2*(k:ℝ) * P.mean (fun w => (moved M (2*k) z w).card) ∧
          -1 ≤ 8*(k:ℝ) * P.mean (drift M (2*k) z)) :
    Subcubic All.{u,v} := by
  apply reduction
  apply fractional_iff.mp
  apply QuadraticFraction.fractional
  intro k hk
  obtain ⟨A,N,step⟩ := hyp k hk
  refine ⟨(4*k+1)*(4*k*A+1),N,?_⟩
  intro α Q _ _ M sc hs large
  obtain ⟨z,l,r⟩ := from_mean M k (A*Fintype.card Q) hk (step M sc hs large)
  refine ⟨z,l.trans ?_,r⟩
  have p : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  calc
    _ ≤ (4*k+1)*Fintype.card Q*(4*k*(A*Fintype.card Q)+Fintype.card Q) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left p _)
    _ = _ := by ring

noncomputable def weight (M : DFA α Q) (h : ℕ) (z : List α) (x : Q) : ℝ :=
  ((min (size M z (M.evalFrom x z)) (h+1) : ℕ):ℝ)

omit [DecidableEq Q] in
/-- The drift can also be expressed as the difference of sums of a single weight function on the starting states. -/
theorem drift_eq (M : DFA α Q) (h : ℕ) (z w : List α) :
    drift M h z w = ∑ x, (weight M h z (M.evalFrom x w) - weight M h z x) := by
  let f (q : Q) := ((min (size M z q) (h+1) : ℕ):ℝ)
  have pair (u : List α) : ∑ q, f q * (size M u q:ℝ) = ∑ x, f (M.evalFrom x u) := by
    have eq (q : Q) : push M u (fun _ => 1) q = (size M u q:ℝ) := by
      simp [push,size]
    simpa only [eq,mul_one,mul_comm] using pair_push M u (fun _ => 1) f
  change ∑ q, f q * ((size M (w++z) q:ℝ) - size M z q) =
    ∑ x, (f (M.evalFrom (M.evalFrom x w) z) - f (M.evalFrom x z))
  simp only [mul_sub,sum_sub_distrib,pair,DFA.evalFrom_of_append]

end CernyBlockDrift
