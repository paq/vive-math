module

public import Cerny.Envelope

/-!
# Compression of Arbitrary Sets

Read v to return into the image, and estimate the shortest length at which a merge occurs there.
Accounting for the first step, the interval-selection offset, and the length of v yields
an upper bound on the cost required by the greedy method.
-/

@[expose] public section

namespace CernyCompression

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyEnvelope CernyRates CernyGreedy CernyPotential
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g : List α} {L J : ℕ}

def spanTime (n J r : ℕ) := divisions (J^8) * ((2*(J^8)+2) * (n+r))

theorem span_large (hj : 0 < J) (n r : ℕ) : n + r ≤ spanTime n J r := by
  have pos := (show 0 < J^8 by positivity).trans_le (le_divisions _)
  exact (Nat.le_mul_of_pos_left _ (show 0 < 2*J^8+2 by omega)).trans
    (Nat.le_mul_of_pos_left _ pos)

theorem price_floor {b c δ x : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 < δ) :
    -(2*δ) ≤ price b c δ x := by
  unfold price
  split
  · exact le_trans (by linarith : -(2*δ) ≤ 0)
      (le_min (le_min (sq_nonneg c) (by positivity)) (by positivity))
  next h =>
    have hy : -δ ≤ x - (1+c)/2 := by linarith
    rw [tail, le_min_iff]
    constructor
    · linarith only [hc, hd, hy]
    · have bounds := rebate_bounds c (x - (1+c)/2)
      have low : 0 ≤ 1+c - rebate c (x - (1+c)/2) := by linarith
      have high : 1+c - rebate c (x - (1+c)/2) ≤ 2 := by linarith
      linarith only [mul_le_mul_of_nonneg_left hy low,
        mul_le_mul_of_nonneg_right high hd.le, sq_nonneg c]

private theorem add_budget {n a r : ℕ} {x : ℚ} (hn : 0 < n) (hj : 0 < J)
    (h : a ≤ r + spanTime n J v.length) (short : J * spanTime n J v.length ≤ n^2)
    (hr : (r : ℚ) / (n : ℚ)^2 ≤ x) : (a : ℚ) / (n : ℚ)^2 ≤ x + 1/(J : ℚ) := by
  have sh : (spanTime n J v.length : ℚ) / (n : ℚ)^2 ≤ 1/(J : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast short
  have le : (a : ℚ) / (n : ℚ)^2 ≤ (r + (spanTime n J v.length : ℚ)) / (n : ℚ)^2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rw [add_div] at le
  exact le.trans (add_le_add hr sh)

theorem until_merge (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(J^8)+2) (divisions (J^8)) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (best : Minimum M (2 * Fintype.card Q ^ 2) g)
    (S : Finset X) (hs : 1 < S.card) (big : 2 * Fintype.card Q ≤ S.card * J)
    (indep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)) :
    (L : ℚ) / (Fintype.card Q : ℚ)^2 ≤
      price (defect (Fintype.card Q) (states M g).card)
        (defect (Fintype.card Q) (Fintype.card X)) (1/(J:ℚ))
        (defect (Fintype.card Q) S.card) + 9/(J : ℚ) := by
  let n := Fintype.card Q
  have j : 0 < J := by omega
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have short : J * spanTime n J v.length ≤ n^2 := st.bounded
  have bound := (Nat.le_mul_of_pos_left _ j).trans short
  have hv : v.length ≤ n^2 := (Nat.le_add_left _ _).trans ((span_large j _ _).trans bound)
  rw [show (9:ℚ)/J = 8/(J:ℚ)+1/(J:ℚ) by ring, ← add_assoc]
  by_cases long : spanTime n J v.length ≤ L
  · obtain ⟨s,t,u,d,cal⟩ := calm st
      ((show 0 < J^8 by positivity).trans_le (le_divisions _)) (by omega) p sc long
    exact add_budget np j cal.close short (estimate hj hn st p sc hsync hv best cal S hs big indep)
  · apply add_budget (r := 0) np j (by simpa using (not_le.mp long).le) short
    have floor := price_floor (b := defect n (states M g).card)
      (x := defect n S.card) (defect_nonneg n (Fintype.card X)) (defect_le_one np _)
      (by positivity : 0 < 1/(J : ℚ))
    rw [Nat.cast_zero, zero_div, show (8:ℚ)/J = 8*(1/(J:ℚ)) by ring]
    linarith only [floor, show 0 < 1/(J:ℚ) by positivity]

omit [Fintype X] in
/-- Converts the survival time of an independent set on the core into a compression length for any image. -/
theorem compress_before {priceAt : ℕ → ℚ} (p : Core M ι π v) (hsync : Sync M)
    (floor : ∀ i, i ≤ Fintype.card Q → 0 ≤ priceAt i)
    (limit : ∀ {L : ℕ} (T : Finset X), 1 < T.card → 2 * Fintype.card Q ≤ T.card * J →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Merges M L (ι x) (ι y)) →
      (L : ℚ) / (Fintype.card Q : ℚ)^2 ≤ priceAt T.card)
    (S : Finset Q) (hs : 1 < S.card) (big : 2 * Fintype.card Q ≤ S.card * J) :
    ∃ w : List α, (run M S w).card < S.card ∧
      (w.length : ℚ) / (Fintype.card Q : ℚ)^2 ≤
        priceAt S.card + (v.length+1 : ℚ) / (Fintype.card Q : ℚ)^2 := by
  let n := Fintype.card Q
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  by_cases quick : (run M S v).card < S.card
  · refine ⟨v,quick,?_⟩
    rw [add_div]
    linarith only [floor _ (card_le_univ S),show 0 ≤ 1/(Fintype.card Q:ℚ)^2 by positivity]
  let T := S.image π
  have size : (run M S v).card = S.card := le_antisymm (run_le _ _ _) (not_lt.mp quick)
  have sizeT : T.card = S.card := by
    rw [← p.run_image S, card_image_of_injective _ p.inj] at size
    exact size
  let P (l : ℕ) := ∃ w : List α, w.length = l ∧ (run M (run M S v) w).card < S.card
  have ex : ∃ l, P l := by
    obtain ⟨w,_,hw⟩ := drop M hsync (run M S v) (size.symm ▸ hs)
    exact ⟨_, w, rfl, hw.trans_eq size⟩
  obtain ⟨w, hw, hcut⟩ := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! zero
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e, run] at hcut
    exact quick hcut
  have indep (x : X) (hx : x ∈ T) (y : X) (hy : y ∈ T) (ne : x ≠ y) :
      ¬ Merges M (Nat.find ex - 1) (ι x) (ι y) := by
    intro hm
    have img {z : X} (hz : z ∈ T) : ι z ∈ run M S v := by
      rw [← p.run_image S]
      exact mem_image_of_mem ι hz
    obtain ⟨u, hu, less⟩ := drop_of_merge M (img hx) (img hy) (p.inj.ne ne) hm
    exact Nat.find_min ex (show u.length < Nat.find ex by omega) ⟨u,rfl,less.trans_eq size⟩
  have le := limit T (by omega) (by rwa [sizeT]) indep
  rw [sizeT] at le
  refine ⟨v ++ w, by rw [run_append]; exact hcut, ?_⟩
  rw [List.length_append,hw,show v.length+Nat.find ex = (Nat.find ex-1)+(v.length+1) by omega,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add le le_rfl

theorem compress (hj : 100 ≤ J) (hn : J^3 ≤ Fintype.card Q)
    (st : Stable M v (2*(J^8)+2) (divisions (J^8)) J)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y) (hsync : Sync M)
    (best : Minimum M (2 * Fintype.card Q ^ 2) g)
    (S : Finset Q) (hs : 1 < S.card) (big : 2 * Fintype.card Q ≤ S.card * J) :
    ∃ w : List α, (run M S w).card < S.card ∧
      (w.length : ℚ) / (Fintype.card Q : ℚ)^2 ≤
        price (defect (Fintype.card Q) (states M g).card)
          (defect (Fintype.card Q) (Fintype.card X)) (1/(J:ℚ))
          (defect (Fintype.card Q) S.card) + 15/(J : ℚ) := by
  let n := Fintype.card Q
  let R := spanTime n J v.length
  let cost := price (defect n (states M g).card)
    (defect n (Fintype.card X)) (1/(J:ℚ)) (defect n S.card)
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have j : 0 < J := by omega
  have short : J * R ≤ n^2 := st.bounded
  have large : n + v.length ≤ R := span_large j _ _
  have pad : (10 : ℚ)/J ≤ 15/J := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  suffices ∃ w : List α, (run M S w).card < S.card ∧
      (w.length : ℚ) / (n : ℚ)^2 ≤ cost + 10/(J : ℚ) by
    obtain ⟨w,small,le⟩ := this
    exact ⟨w, small, le.trans (add_le_add le_rfl pad)⟩
  have pay : cost + (9/(J:ℚ)) + 1/(J:ℚ) = cost + 10/(J:ℚ) := by ring
  rw [← pay]
  let priceAt := fun i => price (defect n (states M g).card)
    (defect n (Fintype.card X)) (1/(J:ℚ)) (defect n i) + 9/(J:ℚ)
  have floor (i) (_ : i ≤ n) : 0 ≤ priceAt i := by
    unfold priceAt
    have pos := price_floor (b := defect n (states M g).card)
      (x := defect n i) (defect_nonneg n (Fintype.card X)) (defect_le_one np _)
      (by positivity : 0 < 1/(J:ℚ))
    rw [show (9:ℚ)/J = 9*(1/(J:ℚ)) by ring]
    linarith only [pos,show 0 < 1/(J:ℚ) by positivity]
  obtain ⟨w,cut,le⟩ := compress_before p hsync floor (fun {_} => until_merge hj hn st p sc hsync best)
    S hs big
  refine ⟨w,cut,le.trans (add_le_add le_rfl ?_)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left J (show v.length+1 ≤ R by omega)).trans short

end CernyCompression
