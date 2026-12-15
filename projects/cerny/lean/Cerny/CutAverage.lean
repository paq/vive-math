module

public import Cerny.MomentScale
public import Cerny.SparseCover
import Mathlib.Algebra.BigOperators.Field

/-!
# Sum of Truncated Degrees

Choose a half-mass set minimizing edges to Y. Truncating at its boundary degree
preserves the minimum edge count inside the truncated sum.
The truncated sum within a single set can be compared to the global average by shifting the image.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H : ℚ} {J K : ℕ}
variable {A P Y : Finset V}
local notation "μ" => mass r (univ : Finset V)

def score (r t : ℚ) (G : V → Finset V) (B P : Finset V) :=
  r * ∑ x ∈ P, cut r t G B x

omit [Fintype V] in
theorem mono (hr : 0 ≤ r) (sub : A ⊆ P) :
    score r t G Y A ≤ score r t G Y P :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => le_max_left _ _)) hr

omit [Fintype V] in
theorem lower (hr : 0 ≤ r) (A Y : Finset V) (t : ℚ) :
    mass r A*t - links r G A Y ≤ score r t G Y A := by
  have le := mul_le_mul_of_nonneg_left (sum_le_sum (s := A) fun x _ =>
    le_max_right 0 (t-mass r (G x ∩ Y))) hr
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,← mul_assoc] at le

omit [Fintype V] in
theorem restricted (hr : 0 ≤ r) (h : ∀ x ∈ A, mass r (G x ∩ Y) ≤ D) :
    mass r A*(t-D) ≤ score r t G Y A :=
  le_trans (by linarith only [links_upper hr A Y h]) (lower hr _ _ _)

theorem exact_score (h : ∀ x ∈ A, mass r (G x ∩ Y) ≤ t)
    (g : ∀ x ∉ A, t ≤ mass r (G x ∩ Y)) :
    score r t G Y univ = mass r A*t - links r G A Y := by
  have sub : (∑ x, cut r t G Y x) = ∑ x ∈ A, (t-mass r (G x ∩ Y)) := by
    rw [← sum_subset (s₁ := A) (s₂ := univ) (f := cut r t G Y) (subset_univ A)
      (fun x _ nx => max_eq_left (sub_nonpos.mpr (g x nx)))]
    exact sum_congr rfl fun x hx => max_eq_right (sub_nonneg.mpr (h x hx))
  rw [score,sub,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,← mul_assoc]
  rfl

private theorem bottom (f : V → ℚ) (n : ℕ) (hn : n ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = n ∧ ∀ x ∈ A, ∀ y ∉ A, f x ≤ f y := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨A,h,le⟩ := ih (by omega)
    have nz : Aᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
    obtain ⟨x,hx,l⟩ := exists_min_image _ f nz
    refine ⟨insert x A,by rw [card_insert_of_notMem (mem_compl.mp hx),h],?_⟩
    intro y hy z hz
    have n := (not_or.mp (mt mem_insert.mpr hz)).2
    rcases mem_insert.mp hy with rfl|a
    · exact l _ (mem_compl.mpr n)
    exact le _ a _ n

theorem median (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (non : Nonempty V) (Y : Finset V) :
    ∃ A : Finset V, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      μ/2 ≤ mass r A ∧ mass r A ≤ μ/2+r ∧
      score r t G Y univ = mass r A*t - links r G A Y := by
  let m := Fintype.card V
  have mp : 0 < m := Fintype.card_pos
  let f (x) := mass r (G x ∩ Y)
  obtain ⟨A,sz,le⟩ := bottom f ((m+1)/2) (by change _ ≤ m; omega)
  obtain ⟨z,hz,lo⟩ := exists_max_image A f (card_pos.mp (by omega))
  refine ⟨A,f z,mass_nonneg h.pos.le _,h.max _,?_,?_,
    exact_score lo (fun _ ny => le _ hz _ ny)⟩
  · have size : (m:ℚ) ≤ 2*A.card := by exact_mod_cast (show m ≤ 2*A.card by omega)
    rw [mass,mass,card_univ]
    change r*m/2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left size h.pos.le]
  · have size : 2*(A.card:ℚ) ≤ m+1 := by exact_mod_cast (show 2*A.card ≤ m+1 by omega)
    rw [mass,mass,card_univ]
    change _ ≤ r*m/2+r
    linarith only [mul_le_mul_of_nonneg_left size h.pos.le,h.pos]

theorem transport (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) {f : V → V} (pr : Nearly G r e f)
    (ht : t ≤ 1) (B : Finset V) :
    score r t G (B.image f) univ ≤ score r t G B univ + 4*e := by
  let F (x) := cut r t G (B.image f) x
  let A := univ.image f
  have fwd (x : V) (_ : x ∈ univ) : F (f x) ≤ cut r t G B x + 3*e := by
    have a := CernySparseCover.reverse_row h hi pr x B
    unfold F cut
    exact max_le (by linarith only [le_max_left 0 (t-mass r (G x ∩ B)),h.error])
      (by linarith only [le_max_right 0 (t-mass r (G x ∩ B)),a])
  have b : (∑ y ∈ A, F y) ≤ ∑ x, (cut r t G B x + 3*e) :=
    (sum_image_le_of_nonneg (fun _ _ => le_max_left _ _)).trans (sum_le_sum fwd)
  have c : (∑ y ∈ Aᶜ, F y) ≤ ∑ _ ∈ Aᶜ, (1:ℚ) := sum_le_sum fun y _ =>
    max_le zero_le_one (sub_le_self _ (mass_nonneg h.pos.le _ ) |>.trans ht)
  have q := mul_le_mul_of_nonneg_left (add_le_add b c) h.pos.le
  rw [sum_add_sum_compl,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_add,mul_add,← mul_assoc] at q
  have w : mass r Aᶜ ≤ e := by
    have l := pr.loss univ
    have eq : mass r A + mass r Aᶜ = μ := by
      rw [mass,mass,mass,← mul_add,← Nat.cast_add,card_add_card_compl,card_univ]
    unfold A at eq ⊢
    linarith only [eq,l]
  have z := mul_le_mul_of_nonneg_right h.total h.error
  unfold mass at z w
  unfold score
  unfold F at q
  linarith only [q,w,z]

theorem spread (s : Scale J) (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (one : ∀ x y, ∃ z, M.step x z = y)
    (pr : ∀ w : List α, w.length ≤ J → Nearly G r e (fun x => M.evalFrom x w))
    (jp : 0 < J) (tiny : 1/(J:ℚ) ≤ 1/10^18)
    (A P : Finset V) (ht : 0 ≤ t) (unit : t ≤ 1)
    (low : ∀ w : List α, w.length ≤ J →
      H ≤ score r t G (A.image (fun x => M.evalFrom x w)) P) :
    μ*H ≤ mass r P*score r t G A univ + 2/10^16 := by
  obtain ⟨n,hn,w,len,osc⟩ := balanced s h hi he one
    (fun z => pr [z] (by simp; omega)) A ht unit
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U (i : Fin n) := A.image (fun x => M.evalFrom x (w i))
  let B (x) := avg (fun i => cut r t G (U i) x)
  have mean (S : Finset V) :
      avg (fun i => score r t G (U i) S) = r * ∑ x ∈ S, B x := by
    unfold score B
    rw [avg_mul_left]
    unfold avg
    rw [sum_comm, sum_div]
  have a := (avg_const (Fin n) H).symm.le.trans
    (avg_mono fun i => low _ (len i))
  have b := avg_upper fun i => transport h hi (pr _ (len i)) unit A
  change H ≤ avg (fun i => score r t G (U i) P) at a
  change avg (fun i => score r t G (U i) univ) ≤ _ at b
  rw [mean] at a b
  have bound (x : V) (_ : x ∈ P) : μ*B x ≤ score r t G A univ + 2/10^16 := by
    have q := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
      (f := fun _ => B x) (g := fun y => B y+1/10^16) fun y _ => osc x y) h.pos.le
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_add,← mul_assoc,← mul_assoc r] at q
    change μ * B x ≤ _ + μ*(1/10^16) at q
    linarith only [q,b,h.total,he,tiny]
  have q := mul_le_mul_of_nonneg_left (sum_le_sum bound) h.pos.le
  rw [← mul_sum,sum_const,nsmul_eq_mul] at q
  have m := h.max P
  have g := mul_le_mul_of_nonneg_left a (mass_nonneg h.pos.le (univ : Finset V))
  unfold mass at q m g ⊢
  linarith only [q,g,m]

end CernyCutAverage
