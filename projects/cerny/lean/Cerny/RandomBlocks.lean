module

public import Cerny.Overlay
public import Cerny.Trace

/-!
# Breaking Many Preimages with a Single Distribution

Start once from each state in the image X of v, and count how many starting states enter
each preimage of v after reading w, counting states that merge along the way separately.
The rank drop of v w v is bounded by the number of preimages whose count differs from 1.
-/

@[expose] public section

namespace CernyRandomBlocks

open Finset CernyRanks CernyReturn CernyScale CernyOverlay CernyPriceIteration
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (v w : List α)
local notation "n" => Fintype.card Q
local notation "X" => states M v

def broken := (X).filter fun p => load M v w v p ≠ 1

def missing := (X).filter fun p => load M v w v p = 0

noncomputable def hit (p : Q) : ℝ := if p ∈ broken M v w then 1 else 0

def Short (P : Mix α) (t : ℕ) := ∀ w ∈ P.words, List.length w ≤ t

def Covers (P : Mix α) (d : ℝ) :=
  ∀ p ∈ X, d ≤ P.mean fun z => hit M v z p

theorem loss :
    (missing M v w).card + (states M (v++w++v)).card = (X).card := by
  rw [← support]
  simpa [missing, Nat.pos_iff_ne_zero] using
    card_filter_add_card_filter_not (s := X) (fun p => load M v w v p = 0)

theorem twice :
    distance M v w v = 2*(missing M v w).card := by
  have eq := distance_eq M v w v
  have lk := loss M v w
  omega

theorem bounds :
    (missing M v w).card ≤ (broken M v w).card ∧
    (broken M v w).card ≤ 2*(missing M v w).card := by
  constructor
  · apply card_le_card
    intro p hp
    obtain ⟨a,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a, by omega⟩
  · rw [← twice,broken,card_filter,distance]
    apply sum_le_sum
    intro p _
    unfold deviation
    split <;> omega

theorem at_least_two (ne : (broken M v w).Nonempty) :
    2 ≤ (broken M v w).card := by
  by_contra! h
  have size := le_antisymm (show (broken M v w).card ≤ 1 by omega) (card_pos.mpr ne)
  obtain ⟨p,hp⟩ := card_eq_one.mp size
  have mem : p ∈ broken M v w := by simp [hp]
  obtain ⟨pm,bad⟩ := mem_filter.mp mem
  have all (q : Q) (hq : q ∈ (X).erase p) : load M v w v q = 1 := by
    obtain ⟨qp,qm⟩ := mem_erase.mp hq
    by_contra no
    have hit : q ∈ broken M v w := mem_filter.mpr ⟨qm,no⟩
    exact qp (mem_singleton.mp (hp ▸ hit))
  have eq := mass M v w v
  rw [← add_sum_erase _ _ pm, sum_congr rfl all, sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem pm] at eq
  have : 0 < (X).card := card_pos.mpr ⟨p,pm⟩
  omega

/-- Linearity of expectation; no independence between groups is assumed. -/
theorem expectation (P : Mix α) :
    (∑ p ∈ X, P.mean fun z => hit M v z p) =
      P.mean fun z => ((broken M v z).card:ℝ) := by
  rw [Mix.sum P X (fun p z => hit M v z p)]
  apply congrArg P.mean
  funext z
  have sub : broken M v z ⊆ X := filter_subset ..
  rw [show (∑ p ∈ X, hit M v z p) = ∑ _p ∈ (X).filter (· ∈ broken M v z), (1:ℝ) by
    rw [sum_filter]; rfl]
  have filt : (X).filter (· ∈ broken M v z) = broken M v z := by
    ext p
    simp only [mem_filter, and_iff_right_of_imp (show p ∈ broken M v z → p ∈ X from @sub p)]
  simp [filt]

variable {M v} {d : ℝ} {P : Mix α} {t : ℕ}

theorem Covers.total (h : Covers M v P d) :
    d*(X).card ≤ P.mean fun z => ((broken M v z).card:ℝ) := by
  rw [← expectation]
  simpa [mul_comm] using (sum_le_sum (s := X) h)

theorem extract {f : List α → ℝ} (h : d ≤ P.mean f) :
    ∃ z ∈ P.words, d ≤ f z := by
  have non : P.words.Nonempty := by
    by_contra! no
    have := P.mass
    simp [no] at this
  obtain ⟨z,hz,top⟩ := exists_max_image P.words f non
  refine ⟨z,hz,h.trans (le_trans ?_ (P.const (f z)).le)⟩
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (top w hw) (P.pos w hw)

theorem compress (s : Short P t) (h : d ≤ P.mean fun z => ((broken M v z).card:ℝ)) :
    ∃ z : List α, z.length ≤ t ∧ d ≤ ((broken M v z).card:ℝ) ∧
      2*((states M (v++z++v)).card:ℝ) + d ≤ 2*((X).card:ℝ) := by
  obtain ⟨z,hz,ok⟩ := extract h
  have eq : ((missing M v z).card:ℝ) + (states M (v++z++v)).card = (X).card :=
    by exact_mod_cast loss M v z
  have b : ((broken M v z).card:ℝ) ≤ 2*((missing M v z).card:ℝ) :=
    by exact_mod_cast (bounds M v z).2
  exact ⟨z,s z hz,ok,by linarith only [eq,b,ok]⟩

/-- A bound on expected word length alone yields the price difference; long words need not be truncated. -/
theorem signal {q : ℕ} {A : ℝ} (best : Opt M (2*q) v)
    (rich : 2*d*n ≤ P.mean fun z => ((broken M v z).card:ℝ))
    (cheap : (q:ℝ)*P.length ≤ A*(n:ℝ)^2) : Signal M q d A := by
  have b : P.mean (fun z => (n:ℝ)^2 * (broken M v z).card + 2*value M q) ≤
      P.mean (fun z => 2*(value M (2*q):ℝ) + 2*(q:ℝ)*z.length) := by
    apply P.mono
    intro z
    have small := (bounds M v z).2.trans_eq (twice M v z).symm
    have up := step best best z
    have raw : n^2 * (broken M v z).card + 2*value M q ≤ 2*value M (2*q) + 2*q*z.length :=
      by linarith only [up,Nat.mul_le_mul_left (n^2) small]
    exact_mod_cast raw
  simp only [Mix.add, Mix.mul, Mix.const] at b
  rw [signal_iff]
  unfold Mix.length at cheap
  linarith only [b, cheap, mul_le_mul_of_nonneg_left rich (sq_nonneg (n:ℝ))]

end CernyRandomBlocks
