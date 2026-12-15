module

public import Cerny.Consensus

/-!
# Fiber-Wise Sum of Pairs Along a Shortest Merging Path

Large fibers use the per-row exception bound. For pairs of small fibers, edges exceeding
the product of excesses are charged to the binary-test graph. With size threshold P,
the total excess-product error is at most 2n²/P plus the degree error.
-/

@[expose] public section

namespace CernyFibreTotal

open Finset CernyBlockCount CernyFibreCuts CernyDenseCuts CernyConsensus
open scoped Classical

variable {Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
variable {π : Q → X} {G : Q → Finset Q} {Γ : X → Finset X} {P d k : ℕ}

noncomputable def fee (π : Q → X) (P : ℕ) (G : Q → Finset Q) (Γ : X → Finset X)
    (x y : X) :=
  ∑ u ∈ (family π P).filter (fun u => u.1 = x),
    ((links π P G Γ u).filter fun v => v.1 = y).card

theorem total_fee (π : Q → X) (P : ℕ) (G : Q → Finset Q) (Γ : X → Finset X) :
    ∑ x, ∑ y, fee π P G Γ x y = edges (links π P G Γ) (family π P) (family π P) := by
  have eq (u : Test X Q) :
      ∑ y, ((links π P G Γ u).filter fun v => v.1 = y).card =
        (links π P G Γ u ∩ family π P).card := by
    have sub : links π P G Γ u ⊆ family π P := filter_subset _ _
    rw [inter_eq_left.mpr sub]
    simpa using sum_fiberwise (links π P G Γ u) Prod.fst (fun _ => (1:ℕ))
  unfold fee edges
  rw [← sum_fiberwise (family π P) Prod.fst (fun u => (links π P G Γ u ∩ family π P).card)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => eq u

private theorem cell (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (symX : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y) (P : ℕ) (x y : X) :
    P * between π G x y ≤
      (P+1)*excess π x*excess π y + P*((excess π x+1)*flag (Γ x) y) +
      P*(excess π y*flag (Γ y) x) + P*faults π G Γ x y + P*faults π G Γ y x +
      P^2*fee π P G Γ x y := by
  have f := between_row onto G Γ x y
  have b := between_row onto G Γ y x
  rw [between_symm symm π y x] at b
  by_cases g : y ∈ Γ x
  · simp only [flag,g,(symX _ _).mp g,↓reduceIte] at f ⊢
    linarith only [Nat.mul_le_mul_left P f,Nat.zero_le (excess π x * excess π y),
      Nat.zero_le (P*faults π G Γ y x),Nat.zero_le (P^2*fee π P G Γ x y)]
  have g' := mt (symX x y).mpr g
  simp only [flag,g,g',↓reduceIte,mul_zero,add_zero] at f b ⊢
  by_cases small : (block π x).card ≤ P
  · by_cases small' : (block π y).card ≤ P
    · by_cases many : excess π x * excess π y < between π G x y
      · obtain ⟨u,hu,v,hv,e,h⟩ := witness onto symm small small' g many
        have pos : 1 ≤ fee π P G Γ x y := by
          apply le_trans _ (single_le_sum (f := fun u : Test X Q =>
            ((links π P G Γ u).filter fun v => v.1 = y).card) (fun _ _ => Nat.zero_le _)
            (show u ∈ (family π P).filter (fun u => u.1 = x) from mem_filter.mpr ⟨hu,e⟩))
          exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
        rw [card_block onto] at small'
        linarith only [Nat.mul_le_mul_left P f,Nat.mul_le_mul_left (P^2) pos,
          Nat.mul_le_mul_left P (show excess π y ≤ P by omega),
          Nat.zero_le (P*faults π G Γ y x),Nat.zero_le (excess π x * excess π y)]
      · linarith only [Nat.mul_le_mul_left P (not_lt.mp many),
          Nat.zero_le (P*faults π G Γ x y),Nat.zero_le (P*faults π G Γ y x),
          Nat.zero_le (P^2*fee π P G Γ x y),Nat.zero_le (excess π x * excess π y)]
    · rw [card_block onto] at small'
      linarith only [Nat.mul_le_mul_left P b,
        Nat.mul_le_mul_left (excess π x) (show P ≤ excess π y by omega),
        Nat.zero_le (P*faults π G Γ x y),Nat.zero_le (P^2*fee π P G Γ x y)]
  · rw [card_block onto] at small
    linarith only [Nat.mul_le_mul_left P f,
      Nat.mul_le_mul_left (excess π y) (show P ≤ excess π x by omega),
      Nat.zero_le (P*faults π G Γ y x),Nat.zero_le (P^2*fee π P G Γ x y)]

theorem count (onto : Function.Surjective π) (symm : ∀ q r, r ∈ G q ↔ q ∈ G r)
    (symX : ∀ x y, y ∈ Γ x ↔ x ∈ Γ y)
    (high : ∀ x, (Γ x).card ≤ d) (bad : ∀ q, (exceptions π G Γ q).card ≤ k)
    (few : P^2 * edges (links π P G Γ) (family π P) (family π P) ≤ Fintype.card Q^2) :
    let n := Fintype.card Q
    let C := n - Fintype.card X
    P * (∑ q, (G q).card) ≤ P * (C^2 + (n+C)*d + 2*n*k) + 2*n^2 := by
  let n := Fintype.card Q
  let m := Fintype.card X
  let C := n-m
  have e : m + C = n := Nat.add_sub_of_le (Fintype.card_le_of_surjective π onto)
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => cell onto symm symX P x y
  simp only [sum_add_distrib, ← mul_sum] at h
  have prod : (∑ x, (P+1)*excess π x * ∑ y, excess π y) = (P+1)*C^2 := by
    rw [← sum_mul,← mul_sum,sum_excess onto]
    change (P+1)*C*C = _
    ring
  have w : (∑ x, (∑ y, excess π y * flag (Γ y) x)) =
      ∑ y, excess π y * (Γ y).card := sum_comm.trans (sum_weight _ _)
  have fl : (∑ x, ∑ y, faults π G Γ y x) = ∑ q, (exceptions π G Γ q).card :=
    sum_comm.trans (sum_faults _ _ _)
  have rate : (∑ x, (excess π x+1)*(Γ x).card) + (∑ x, excess π x*(Γ x).card) ≤
      (n+C)*d := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ x, (excess π x+1+excess π x)*d := by
        apply sum_le_sum
        intro x _
        rw [← add_mul]
        exact Nat.mul_le_mul_left _ (high x)
      _ = _ := by
        rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_excess onto,sum_const,
          Nat.nsmul_eq_mul,mul_one,card_univ]
        change (C+m+C)*d = _
        rw [add_comm C m,e]
  simp_rw [sum_flag] at h
  rw [sum_between,prod,w,fl,sum_faults,total_fee] at h
  dsimp only
  change P * (∑ q, (G q).card) ≤ P * (C^2 + (n+C)*d + 2*n*k) + 2*n^2
  linarith only [h,Nat.mul_le_mul_left P rate,Nat.mul_le_mul_left P (sum_exceptions_le bad),
    few,Nat.pow_le_pow_left (show C ≤ n from Nat.sub_le _ _) 2]

end CernyFibreTotal
