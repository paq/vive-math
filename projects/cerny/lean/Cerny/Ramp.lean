module

public import Cerny.Half
import Mathlib.Algebra.BigOperators.Field

/-!
# Expanding a set of small internal degree up to half

Take the difference of two cut sums. The difference is constant on states of degree at most D
and vanishes on states slightly above D. We use that the same family of words simultaneously
aligns the averages of both cut sums.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H : ℚ} {J K : ℕ}
variable {A P Y : Finset V}
local notation "μ" => mass r (univ : Finset V)


def ramp (r D : ℚ) (G : V → Finset V) (Y : Finset V) (x : V) :=
  cut r (D+2/10^13) G Y x - cut r (D+1/10^13) G Y x

omit [Fintype V] in
theorem ramp_range (G : V → Finset V) (Y : Finset V) (x : V) :
    0 ≤ ramp r D G Y x ∧ ramp r D G Y x ≤ 1/10^13 := by
  unfold ramp cut
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith only [le_max_left 0 (D+1/10^13-mass r (G x ∩ Y))]
  linarith only [le_max_right 0 (D+1/10^13-mass r (G x ∩ Y))]

omit [Fintype V] in
theorem ramp_full {x : V} (le : mass r (G x ∩ Y) ≤ D+1/10^13) :
    ramp r D G Y x = 1/10^13 := by
  unfold ramp cut
  rw [max_eq_right (by linarith only [le] : 0 ≤ D+2/10^13-mass r (G x ∩ Y)),
    max_eq_right (sub_nonneg.mpr le)]
  ring

def below (r D : ℚ) (G : V → Finset V) (Y : Finset V) :=
  univ.filter fun x => mass r (G x ∩ Y) ≤ D+3/10^13

theorem Tests.ramp_upper (h : Tests M G r p e J K)
    {f : V → V} (pr : Nearly G r e f) :
    r * (∑ x, ramp r D G (Y.image f) x) ≤
      (mass r (below r D G Y)+1/10^30)*(1/10^13) := by
  have fine := h.he.trans h.scale.precise
  let T := univ.image f
  let B := below r D G Y
  let L := B.image f ∪ Tᶜ
  have cover (x : V) (nx : x ∉ L) : ramp r D G (Y.image f) x = 0 := by
    have mem : x ∈ T := not_not.mp (fun a => nx (mem_union_right _ (mem_compl.mpr a)))
    obtain ⟨y,_,rfl⟩ := mem_image.mp mem
    have bad : D+3/10^13 < mass r (G y ∩ Y) := lt_of_not_ge fun low =>
      nx (mem_union_left _ (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,low⟩ : y ∈ B)))
    have rev := CernySparseCover.reverse_row h.data h.hi pr y Y
    unfold ramp cut
    rw [max_eq_left (by linarith only [fine,bad,rev] :
      D+2/10^13-mass r (G (f y) ∩ Y.image f) ≤ 0),
      max_eq_left (by linarith only [fine,bad,rev] :
      D+1/10^13-mass r (G (f y) ∩ Y.image f) ≤ 0),sub_self]
  have rest : mass r Tᶜ ≤ 1/10^30 := by
    have eq : mass r T + mass r Tᶜ = μ := by
      rw [mass,mass,mass,← mul_add,← Nat.cast_add,card_add_card_compl,card_univ]
    unfold T at *
    linarith only [eq,pr.loss univ,fine]
  have size : mass r L ≤ mass r B+1/10^30 := by
    unfold L
    linarith only [rest,mass_image h.data.pos.le f B,mass_union r (B.image f) Tᶜ,
      mass_nonneg h.data.pos.le (B.image f ∩ Tᶜ)]
  rw [← sum_subset (subset_univ L) (fun x _ nx => cover x nx)]
  have bound := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := L) fun x _ => (ramp_range (r := r) (D := D) G (Y.image f) x).2)
    h.data.pos.le
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right size (by norm_num))

theorem Tests.ramp_lower (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (w : List α) (hw : w.length ≤ J) :
    (mass r P/2 - 1/10^18)*(1/10^13) ≤
      r * ∑ x ∈ P, ramp r D G (Y.image (fun x => M.evalFrom x w)) x := by
  let f := fun x => M.evalFrom x w
  let U := P ∩ Y.image f
  have size : mass r P/2 - 1/10^18 ≤ mass r U := sub_le_iff_le_add.mpr (live.1.trans (live.2 w hw))
  have inside (x : V) (hx : x ∈ U) : ramp r D G (Y.image f) x = 1/10^13 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    apply ramp_full
    exact ((h.short w hw).row y Y).trans
      (add_le_add (cap y hy) ((h.he.trans h.scale.precise).trans (by norm_num)))
  have sub : ∑ x ∈ U, ramp r D G (Y.image f) x ≤ ∑ x ∈ P, ramp r D G (Y.image f) x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun x _ _ => (ramp_range _ _ _).1)
  rw [sum_congr rfl inside,sum_const,nsmul_eq_mul] at sub
  exact (mul_le_mul_of_nonneg_right size (by norm_num : (0:ℚ) ≤ 1/10^13)).trans
    (by rw [mass,mul_assoc]; exact mul_le_mul_of_nonneg_left sub h.data.pos.le)

theorem Tests.wide (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (limit : D ≤ 1/2)
    (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D) (size : 1/10000 ≤ mass r P) :
    μ/2 ≤ mass r (below r D G Y)+1/10^12 := by
  obtain ⟨n,hn,w,len,osc⟩ := balanced_all h.scale h.data h.hi h.he h.one
    (fun z => h.short [z] (by simp; exact h.pos)) Y
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U (i : Fin n) := Y.image (fun x => M.evalFrom x (w i))
  let B (x : V) := avg (fun i => ramp r D G (U i) x)
  have near (x y : V) : B x ≤ B y+2/10^30 := by
    have first := osc (D+2/10^13) (by linarith) (by linarith) x y
    have last := osc (D+1/10^13) (by linarith) (by linarith) y x
    have delta (q : V) : B q =
        avg (fun i => cut r (D+2/10^13) G (U i) q) -
        avg (fun i => cut r (D+1/10^13) G (U i) q) := by
      unfold B ramp avg
      rw [sum_sub_distrib,sub_div]
    rw [delta,delta]
    unfold U
    linarith only [first,last]
  have mean (S : Finset V) :
      avg (fun i => r * ∑ x ∈ S, ramp r D G (U i) x) = r * ∑ x ∈ S, B x := by
    unfold B
    rw [avg_mul_left]
    unfold avg
    rw [sum_comm,sum_div]
  have a := (avg_const (Fin n) _).symm.le.trans
    (avg_mono fun i => h.ramp_lower live cap _ (len i))
  have b := avg_upper fun i => h.ramp_upper (Y := Y) (D := D) (h.short _ (len i))
  change _ ≤ avg (fun i => r * ∑ x ∈ P, ramp r D G (U i) x) at a
  change avg (fun i => r * ∑ x, ramp r D G (U i) x) ≤ _ at b
  rw [mean] at a b
  have row (x : V) (_ : x ∈ P) :
      μ*B x ≤ mass r (below r D G Y)*(1/10^13)+3/10^30 := by
    have q := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
      (f := fun _ => B x) (g := fun y => B y+2/10^30) fun y _ => near x y) h.data.pos.le
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_add,← mul_assoc,← mul_assoc r] at q
    change μ * B x ≤ _ + μ*(2/10^30) at q
    linarith only [q,b,h.data.total]
  have q := mul_le_mul_of_nonneg_left (sum_le_sum row) h.data.pos.le
  rw [← mul_sum,sum_const,nsmul_eq_mul] at q
  have u := mul_le_mul_of_nonneg_left a (mass_nonneg h.data.pos.le (univ : Finset V))
  apply le_of_mul_le_mul_left _ (show 0 < mass r P by linarith only [size])
  have top := h.data.max P
  have total := h.data.total
  unfold mass at *
  linarith only [u,q,top,total,size]

/-- Keeps Y itself and imposes the degree condition only on the added states needed to make up the shortfall. -/
theorem Tests.pad (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (limit : D ≤ 1/2)
    (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D) (size : 1/10000 ≤ mass r P)
    {L : ℚ} (non : 0 ≤ L) (space : μ/2 ≤ mass r Y + L) :
    ∃ A : Finset V, Y ⊆ A ∧ μ/2 ≤ mass r A+1/10^12 ∧
      mass r (A \ Y) ≤ L ∧ ∀ x ∈ A, mass r (G x ∩ Y) ≤ D+3/10^13 := by
  let B := below r D G Y
  have sub : Y ⊆ B := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(cap x hx).trans (le_add_of_nonneg_right (by norm_num))⟩
  have high := h.wide live hd limit cap size
  have hr : r ≤ 1/10^12 := by
    linarith only [h.data.unit,pow_le_pow_left₀ (by positivity) h.tiny 2]
  let n := Fintype.card V/2
  have m : μ/2 ≤ r*(n:ℚ)+1/10^12 ∧ r*(n:ℚ) ≤ μ/2 := by
    have lo : 2*(n:ℚ) ≤ Fintype.card V := by
      exact_mod_cast (show 2*n ≤ Fintype.card V by unfold n; omega)
    have hi : (Fintype.card V:ℚ) ≤ 2*n+1 := by
      exact_mod_cast (show Fintype.card V ≤ 2*n+1 by unfold n; omega)
    rw [mass,card_univ]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left lo h.data.pos.le,
      mul_le_mul_of_nonneg_left hi h.data.pos.le,hr]
  have pick : ∃ A : Finset V, Y ⊆ A ∧ A ⊆ B ∧ μ/2 ≤ mass r A+1/10^12 ∧
      mass r A ≤ mass r Y + L := by
    rcases le_total n Y.card with big | small
    · have bound := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr big) h.data.pos.le
      exact ⟨Y,Subset.refl _,sub,m.1.trans (add_le_add bound le_rfl),le_add_of_nonneg_right non⟩
    rcases le_total B.card n with short | enough
    · have bound := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr short) h.data.pos.le
      exact ⟨B,sub,Subset.refl _,high,bound.trans (m.2.trans space)⟩
    obtain ⟨A,left,right,sz⟩ := exists_subsuperset_card_eq sub small enough
    have eq : mass r A = r*(n:ℚ) := by rw [mass,sz]
    exact ⟨A,left,right,by rw [eq]; exact m.1,by rw [eq]; exact m.2.trans space⟩
  obtain ⟨A,left,right,up,sz⟩ := pick
  refine ⟨A,left,up,?_,fun _ hx => (mem_filter.mp (right hx)).2⟩
  have l := mass_diff r A Y
  rw [inter_eq_right.mpr left] at l
  linarith only [l,sz]

end CernyCutAverage
