module

public import Cerny.FixedReduction
public import Cerny.OrbitSpan

/-!
# Varying the cost per rank drop to extract a long plateau

Double the cost P repeatedly. At some scale, an optimal word v has length small
compared to Pn, so applying v twice with a word inserted in between loses few points.
Meanwhile, inserting a word of length at most P at any single position in v drops no points at all.
-/

@[expose] public section

namespace CernySandwich

open Finset CernyRanks CernyReturn CernyFixedDepth CernySparseCore CernyFixedReduction
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (P : ℕ)

def score (w : List α) := w.length + P * (states M w).card

/-- Among words of equal cost, prefer the one with smaller rank. -/
structure Best (w : List α) : Prop where
  opt : ∀ z, score M P w ≤ score M P z
  tie : ∀ z, score M P z ≤ score M P w → (states M w).card ≤ (states M z).card

theorem exists_best : ∃ w, Best M P w := by
  have ex : ∃ s, ∃ w, score M P w = s := ⟨_,[],rfl⟩
  have rank : ∃ r, ∃ w, score M P w = Nat.find ex ∧ (states M w).card = r := by
    obtain ⟨w,h⟩ := Nat.find_spec ex
    exact ⟨_,w,h,rfl⟩
  obtain ⟨w,hw,eq⟩ := Nat.find_spec rank
  refine ⟨w,fun z => hw.le.trans (Nat.find_min' ex ⟨z,rfl⟩),fun z hz => ?_⟩
  exact eq.le.trans (Nat.find_min' rank ⟨z,le_antisymm (hz.trans hw.le)
    (Nat.find_min' ex ⟨z,rfl⟩),rfl⟩)

variable {M P} {w : List α} {b j p n : ℕ}

theorem Best.paid (h : Best M P w) :
    w.length + P * (states M w).card ≤ P * Fintype.card Q := by
  simpa [score,states,run] using h.opt []

/-- The length bound may be extended by P steps before any rank drop occurs. -/
theorem Best.plateau (h : Best M P w) : Minimum M (w.length+P) w := by
  refine ⟨by omega,fun z hz => ?_⟩
  by_contra! lt
  have gap := Nat.mul_le_mul_left P (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at gap
  exact lt.not_ge (h.tie z (by unfold score; omega))

theorem Best.insert (h : Best M P w) {l r : List α} (cut : w = l ++ r)
    (z : List α) (len : z.length ≤ P) :
    (states M w).card ≤ (states M (l++z++r)).card := by
  apply h.plateau.low
  rw [cut,List.length_append,List.length_append,List.length_append]
  omega

theorem Best.left (h : Best M P w) (z : List α) (len : z.length ≤ P) :
    states M (z++w) = states M w := by
  have sub : states M (z++w) ⊆ states M w := by
    rw [states,run_append]
    exact image_mono _ (subset_univ _)
  exact eq_of_subset_of_card_le sub (h.plateau.low _ (by rw [List.length_append]; omega))

theorem Best.right (h : Best M P w) (z : List α) (len : z.length ≤ P) :
    Set.InjOn (fun x => M.evalFrom x z) (states M w) := by
  apply card_image_iff.mp
  exact le_antisymm card_image_le (by
    rw [states_append]
    exact h.plateau.low _ (by rw [List.length_append]; omega))

/-- Only the cost of the second copy of w needs to be counted. -/
theorem Best.sandwich (h : Best M P w) (z : List α) :
    P * (states M w).card ≤ P * (states M (w++z++w)).card + z.length + w.length := by
  have cost := h.opt (w++z++w)
  simp only [score,List.length_append] at cost
  omega

theorem Best.lower (h : Best M P w) (hs : Sync M) (big : 2 ≤ (states M w).card) :
    P < w.length + (Fintype.card Q - (states M w).card + 1) := by
  obtain ⟨z,len,drop⟩ := CernyOrbitSpan.short_prepend M hs big (v := w) rfl
  by_contra! le
  apply drop.not_ge
  change (states M w).card ≤ (run M (run M univ w) (z++w)).card
  rw [← run_append]
  exact h.plateau.low _ (by rw [List.length_append,List.length_append]; omega)

/-- At one of the prices p, 2p, …, 2^(2b)p, we obtain |w| ≤ Pn/b.
    Neither synchronizability nor strong connectivity is assumed. -/
theorem choose_price (M : DFA α Q) (hp : 0 < p) (hb : 0 < b) :
    ∃ P w, p ≤ P ∧ P ≤ 2^(2*b)*p ∧ Best M P w ∧ b*w.length ≤ P*Fintype.card Q := by
  by_contra! bad
  let n := Fintype.card Q
  have step (i : ℕ) (hi : i ≤ 2*b) :
      ∀ w, Best M (2^i*p) w →
        2*b*score M (2^i*p) w + i*(2^i*p)*n ≤ 2*b*(2^i*p)*n := by
    induction i with
    | zero =>
      intro w best
      simpa [score,mul_assoc,n] using Nat.mul_le_mul_left (2*b) best.paid
    | succ i ih =>
      intro z hz
      let P := 2^i*p
      have lo : p ≤ P := Nat.le_mul_of_pos_left p (by positivity)
      have up : P ≤ 2^(2*b)*p :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨w,best⟩ := exists_best M P
      have cost := bad P w lo up best
      have prev := ih (by omega) w best
      have eq : 2^(i+1)*p = 2*P := by unfold P; ring
      rw [eq] at hz ⊢
      have opt := Nat.mul_le_mul_left (2*b) (hz.opt w)
      change 2*b*score M P w + i*P*n ≤ 2*b*P*n at prev
      change P*n < b*w.length at cost
      unfold score at prev opt ⊢
      linarith only [cost,prev,opt]
  obtain ⟨w,best⟩ := exists_best M (2^(2*b)*p)
  have endpt := step (2*b) le_rfl w best
  have len : 0 < score M (2^(2*b)*p) w := by
    have ne := card_pos.mpr (states_nonempty M w)
    unfold score
    positivity
  have pos : 0 < 2*b*score M (2^(2*b)*p) w := by positivity
  omega

/-- The same parameter b sets both the quadratic-time multiple and the two-step error margin. -/
structure Window (M : DFA α Q) (b P : ℕ) (w : List α) : Prop where
  best : Best M P w
  high : b^2 * Fintype.card Q ≤ P
  cheap : b*w.length ≤ P*Fintype.card Q

theorem window (M : DFA α Q) (hb : 0 < b) (hp : b^2*Fintype.card Q ≤ p) :
    ∃ P w, p ≤ P ∧ P ≤ 2^(2*b)*p ∧ Window M b P w := by
  have pos := CernyRankClock.card_pos M
  obtain ⟨P,w,l,u,best,cheap⟩ := choose_price M ((by positivity : 0 < b^2*Fintype.card Q).trans_le hp) hb
  exact ⟨P,w,l,u,best,hp.trans l,cheap⟩

/-- For an arbitrary word z, count the length of w and the quadratic-time costs separately. -/
theorem Window.product (h : Window M b P w) (hb : 0 < b)
    {i e : ℕ} (z : List α) (len : z.length ≤ i*w.length + e*(b*Fintype.card Q^2)) :
    b*(states M w).card ≤ b*(states M z).card + (i+e)*Fintype.card Q := by
  let n := Fintype.card Q
  have np := CernyRankClock.card_pos M
  have pos : 0 < P := (show 0 < b^2*Fintype.card Q by positivity).trans_le h.high
  have lhs : P * (states M w).card ≤ z.length + P * (states M z).card :=
    (Nat.le_add_left _ _).trans (h.best.opt z)
  have fee := Nat.mul_le_mul_right (e*n) h.high
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold n at fee
  linarith only [Nat.mul_le_mul_left b lhs,Nat.mul_le_mul_left b len,
    Nat.mul_le_mul_left i h.cheap,fee]

/-- Even after moving Qw by z, at most 2n/b preimages of w become empty. -/
theorem Window.near (h : Window M b P w) (hb : 0 < b)
    (z : List α) (len : z.length ≤ b*Fintype.card Q^2) :
    b*(states M w).card ≤ b*(states M (w++z++w)).card + 2*Fintype.card Q := by
  have pos := CernyRankClock.card_pos M
  have pp : 0 < P := (show 0 < b^2*Fintype.card Q by positivity).trans_le h.high
  have fee := Nat.mul_le_mul_right (Fintype.card Q) h.high
  apply Nat.le_of_mul_le_mul_left _ pp
  linarith only [Nat.mul_le_mul_left b (h.best.sandwich z),Nat.mul_le_mul_left b len,
    h.cheap,fee]

/-- Finite dichotomy with the price range fixed in advance:
    either a small image is reached, or we obtain a large image simultaneously stable under all short words. -/
theorem quadratic_test (M : DFA α Q) (hb : 0 < b) (j : ℕ) :
    (∃ w, w.length ≤ (2^(2*b)*b^2)*Fintype.card Q^2 ∧ j*rest M w ≤ Fintype.card Q) ∨
      ∃ P w, P ≤ (2^(2*b)*b^2)*Fintype.card Q ∧
        Window M b P w ∧ Fintype.card Q < j*rest M w := by
  obtain ⟨P,w,_,up,h⟩ := window M hb (le_refl _)
  rw [← mul_assoc] at up
  rcases le_or_gt (j*rest M w) (Fintype.card Q) with small | big
  · left
    refine ⟨w,?_,small⟩
    have len : w.length ≤ P*Fintype.card Q := (Nat.le_add_right _ _).trans h.best.paid
    linarith only [len,Nat.mul_le_mul_right (Fintype.card Q) up]
  · exact Or.inr ⟨P,w,up,h,big⟩

def scale (j b : ℕ) := 2*j*2^(2*b)

/-- Conversely, after assuming the cubic coefficient 1/j fails, b may be chosen arbitrarily;
    the resulting lower bound on P is quadratic for each b. -/
theorem slow_window (hs : Sync M) (slow : Slow M j) (hj : 0 < j) (hb : 0 < b)
    (large : scale j b * b^2 ≤ Fintype.card Q) :
    ∃ P w, Fintype.card Q^2 / scale j b ≤ P ∧ 2*j*P ≤ Fintype.card Q^2 ∧
      Window M b P w ∧ Fintype.card Q < j*rest M w := by
  let n := Fintype.card Q
  have sp : 0 < scale j b := by unfold scale; positivity
  have low : b^2*n ≤ n^2 / scale j b := by
    rw [Nat.le_div_iff_mul_le sp]
    change scale j b * b^2 ≤ n at large
    linarith only [Nat.mul_le_mul_right n large]
  obtain ⟨P,w,lo,up,h⟩ := window M hb low
  have cap : 2*j*P ≤ n^2 := calc
    _ ≤ 2*j*(2^(2*b)*(n^2 / scale j b)) := Nat.mul_le_mul_left _ up
    _ = scale j b * (n^2 / scale j b) := by rw [← mul_assoc]; rfl
    _ ≤ _ := Nat.mul_div_le _ _
  refine ⟨P,w,lo,cap,h,?_⟩
  by_contra! le
  obtain ⟨z,len,reset⟩ := after M hs w
  refine slow ⟨z,?_,reset⟩
  have cost : w.length ≤ P*n := (Nat.le_add_right _ _).trans h.best.paid
  change j*rest M w ≤ n at le
  change z.length ≤ w.length + rest M w * n.choose 2 at len
  change j*z.length ≤ n^3
  linarith only [Nat.mul_le_mul_left j len,Nat.mul_le_mul_left j cost,
    Nat.mul_le_mul_right n cap,Nat.mul_le_mul le (twice_pairs n)]

end CernySandwich
