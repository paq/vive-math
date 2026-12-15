module

public import Cerny.Half
public import Cerny.FibreWeight

/-!
# Shifting Two Weight Thresholds Simultaneously

Assume endpoints of every edge have nonpositive weight sum. For t > 0, no edge connects
vertices of weight ≥ t to vertices of weight > −t. Bounding the combined size of these
two sets bounds the sum of weights clipped to [−h, h] using finitely many breakpoints.
-/

@[expose] public section

namespace CernyThresholdSum

open CernyExpansion CernyLinkExtrema CernyCutAverage CernyCoverage Finset
open scoped Classical

variable {V α : Type*} {r t h c x z : ℚ}

def trim (t x : ℚ) := min t (max 0 x) - min t (max 0 (-x))

theorem trim_ge (ht : 0 ≤ t) (x : ℚ) : min t x ≤ trim t x := by
  unfold trim
  rcases le_total 0 x with a|a
  · rw [max_eq_right a,max_eq_left (neg_nonpos.mpr a),min_eq_right ht,sub_zero]
  rw [max_eq_left a,max_eq_right (neg_nonneg.mpr a),min_eq_right ht,min_eq_right (a.trans ht)]
  linarith only [min_le_right t (-x)]

private theorem change_min (hz : 0 ≤ z) (lt : z < t)
    (next : x < t → x ≤ z) :
    min t (max 0 x)-min z (max 0 x) = if t ≤ x then t-z else 0 := by
  split
  next up =>
    have a := up.trans (le_max_right 0 x)
    rw [min_eq_left a,min_eq_left (lt.le.trans a)]
  next low =>
    have a := max_le hz (next (not_le.mp low))
    rw [min_eq_right (a.trans lt.le),min_eq_right a,sub_self]

private theorem rise (hz : 0 ≤ z) (lt : z < t)
    (a : x < t → x ≤ z) (b : -x < t → -x ≤ z) :
    trim t x-trim z x =
      (t-z)*((if t ≤ x then 1 else 0)+(if -t < x then 1 else 0)-1) := by
  unfold trim
  have q := change_min hz lt a
  have p := change_min hz lt b
  split_ifs at p <;> split_ifs at q ⊢ <;> linarith

theorem sum_bound (r : ℚ) (hh : 0 ≤ h) (B : Finset V) (w : V → ℚ)
    (levels : ∀ t, 0 < t → t ≤ h →
      mass r (B.filter (fun x => t ≤ w x)) + mass r (B.filter (fun x => -t < w x)) ≤ c) :
    r * ∑ x ∈ B, trim h (w x) ≤ h*(c-mass r B) := by
  let L := fun t => r * ∑ x ∈ B, trim t (w x)
  let K := insert 0 (insert h (B.image w ∪ B.image (fun x => -w x)))
  let bad := K.filter fun q => 0 ≤ q ∧ q ≤ h ∧ q*(c-mass r B) < L q
  by_contra! fail
  have nz : bad.Nonempty := ⟨h,mem_filter.mpr ⟨by simp [K],hh,le_rfl,fail⟩⟩
  obtain ⟨t,ht,first⟩ := exists_min_image _ id nz
  obtain ⟨_,low,top,big⟩ := mem_filter.mp ht
  have pos : 0 < t := by
    rcases low.eq_or_lt with eq|lt
    · subst t
      simp [L,trim] at big
    exact lt
  let S := K.filter (· < t)
  have non : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,pos⟩⟩
  obtain ⟨z,hz,prev⟩ := exists_max_image _ id non
  obtain ⟨mem,lt⟩ := mem_filter.mp hz
  have ge : 0 ≤ z := prev _ (mem_filter.mpr ⟨mem_insert_self _ _,pos⟩)
  have up : L z ≤ z*(c-mass r B) := le_of_not_gt fun e =>
    lt.not_ge (first _ (mem_filter.mpr ⟨mem,ge,lt.le.trans top,e⟩))
  let A := B.filter fun x => t ≤ w x
  let D := B.filter fun x => -t < w x
  have row (x : V) (hx : x ∈ B) :
      trim t (w x)-trim z (w x) = (t-z)*(incidence A x + incidence D x - 1) := by
    unfold incidence A D
    simp only [mem_filter,hx,true_and]
    refine rise ge lt (fun a => prev _ (mem_filter.mpr ⟨?_,a⟩))
      (fun b => prev _ (mem_filter.mpr ⟨?_,b⟩))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem w hx)))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx)))
  have number (U : Finset V) (sub : U ⊆ B) :
      r * ∑ x ∈ B, incidence U x = mass r U := by
    simp [incidence,sum_ite_mem,inter_eq_right.mpr sub,mass]
  have a := congrArg (r * ·) (sum_congr rfl row)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    mul_sub,mul_left_comm r (t-z),mul_sub,mul_add,number A (filter_subset _ _),
    number D (filter_subset _ _)] at a
  change L t-L z = (t-z)*(mass r A + mass r D - mass r B) at a
  have step := mul_le_mul_of_nonneg_left (show mass r A + mass r D ≤ c from levels t pos top)
    (sub_nonneg.mpr lt.le)
  exact big.not_ge (by linarith only [a,up,step])

variable [Fintype V] [DecidableEq V] {M : DFA α V} {G : V → Finset V} {J K : ℕ} {p e a : ℚ}

local notation "μ" => mass r (univ : Finset V)

theorem no_edges (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p)
    {A B : Finset V} (none : ∀ x ∈ A, ∀ y ∈ B, y ∉ G x)
    (ha : 1/10^9 ≤ mass r A) (hb : 1/10^9 ≤ mass r B) :
    mass r A + mass r B ≤ μ - p + 2/10^9 := by
  have zero : links r G A B = 0 := by
    have row (x : V) (hx : x ∈ A) : G x ∩ B = ∅ := eq_empty_of_forall_notMem fun y h =>
      none x hx y (mem_inter.mp h).2 (mem_inter.mp h).1
    rw [links,sum_eq_zero (fun x hx => by rw [row x hx]; simp [mass]),mul_zero]
  have dat : Data G r p e ((1/(J:ℚ))^2) (1/10^9) :=
    {d.data with ge := by norm_num,le := deg}
  have q := pollard dat d.keep d.long d.one d.sync ha hb
  linarith only [q,zero,pow_le_pow_left₀ (by positivity) d.tiny 2]

theorem clipped (d : Tests M G r p e J K) (deg : 1/10^9 ≤ p) (hh : 0 ≤ h)
    (B : Finset V) (w : V → ℚ)
    (edge : ∀ x y, y ∈ G x → w x + w y ≤ 0)
    (small : a ≤ mass r B) (cap : a ≤ 2*mass r B - μ + p) :
    r * ∑ x ∈ B, trim h (w x) ≤ h*(mass r B-a+2/10^9) := by
  rw [show mass r B-a+2/10^9 = 2*mass r B-a+2/10^9 - mass r B by ring]
  apply sum_bound r hh
  intro t pos _
  let A := B.filter fun x => t ≤ w x
  let D := B.filter fun y => -t < w y
  have sub : A ⊆ D := fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
    by linarith only [pos,(mem_filter.mp hx).2]⟩
  change mass r A + mass r D ≤ _
  rcases le_total (mass r A) (1/10^9) with lo|hi
  · have up : mass r D ≤ mass r B := mass_mono d.data.pos.le (filter_subset _ _)
    linarith only [lo,up,small]
  have none (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ D) : y ∉ G x := fun g => by
    linarith only [(mem_filter.mp hx).2,(mem_filter.mp hy).2,edge _ _ g]
  have le := no_edges d deg none hi (hi.trans (mass_mono d.data.pos.le sub))
  linarith only [le,cap]

end CernyThresholdSum
