module

public import Cerny.Overlay
public import Cerny.Footprint

/-!
# Compression lengths by rank and optima by price

Record the time to reach rank at most r as a sequence. The optimal value at a
given price is the minimum of this sequence plus a linear function. In a limit
of strongly connected automata, the optimal value never reaches 1 as the price
increases.
-/

@[expose] public section

namespace CernyPriceRank

open Finset CernyRanks CernyReturn CernyFixedDepth CernyScale CernyPriceLimit
open CernyFixedReduction CernyArea Filter
open scoped Classical Topology

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] {M : DFA α Q}
local notation "n" => Fintype.card Q

theorem exists_time (hs : Sync M) (r : ℕ) :
    ∃ t : ℕ, ∃ w : List α, w.length = t ∧ rest M w ≤ r := by
  obtain ⟨w,q,h⟩ := hs
  refine ⟨_,w,rfl,?_⟩
  have one : (states M w).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (h x).trans (h y).symm
  unfold rest
  omega

noncomputable def time (hs : Sync M) (r : ℕ) := Nat.find (exists_time hs r)

theorem attain (hs : Sync M) (r : ℕ) :
    ∃ w : List α, w.length = time hs r ∧ rest M w ≤ r := Nat.find_spec (exists_time hs r)

theorem least (hs : Sync M) {r : ℕ} {w : List α} (le : rest M w ≤ r) :
    time hs r ≤ w.length := Nat.find_min' (exists_time hs r) ⟨w,rfl,le⟩

theorem slope (hs : Sync M) (r : ℕ) :
    time hs (r+1) ≤ time hs r ∧ time hs r ≤ time hs (r+1) + (Fintype.card Q).choose 2 := by
  constructor
  · obtain ⟨w,eq,le⟩ := attain hs r
    exact (least hs (le.trans (Nat.le_succ _))).trans eq.le
  · obtain ⟨w,eq,le⟩ := attain hs (r+1)
    by_cases h : rest M w ≤ r
    · exact (least hs h).trans (eq.le.trans (Nat.le_add_right _ _))
    unfold rest at le h
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (states M w).card by omega)
    obtain ⟨z,len,drop⟩ := drop_of_merge M hp hq ne (pair_bound M hs p q)
    rw [run,states_append] at drop
    exact (least hs (w := w++z) (by unfold rest; omega)).trans
      (by rw [List.length_append,eq]; omega)

/-- Recover the optimal cost from the compression lengths by target rank. -/
theorem envelope (hs : Sync M) (q : ℕ) :
    (∀ r, value M q ≤ q*time hs r + n^2*(r+1)) ∧
    (∃ r < n, value M q = q*time hs r + n^2*(r+1)) := by
  have low (r : ℕ) : value M q ≤ q*time hs r + n^2*(r+1) := by
    obtain ⟨w,eq,le⟩ := attain hs r
    unfold rest at le
    exact (lower M q w).trans (Nat.add_le_add (by rw [eq])
      (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨v,best⟩ := optimum M q
  have same : rest M v + 1 = (states M v).card := by
    have := card_pos.mpr (states_nonempty M v)
    unfold rest
    omega
  refine ⟨low,rest M v,?_,le_antisymm (low _) ?_⟩
  · have := card_le_univ (states M v)
    omega
  · rw [same,← best.eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (least hs le_rfl)) le_rfl

theorem rank_lower {q : ℕ} {v : List α} (best : Opt M (2*q) v) :
    2*value M q ≤ value M (2*q) + n^2*(states M v).card := by
  have low := lower M q v
  rw [← best.eq]
  unfold cost at *
  linarith only [low]

theorem wait {q t : ℕ} {v : List α} (best : Opt M q v) (cheap : q*t < n^2) :
    Wait M t v := by
  intro u z len
  have b := best (u++v++z)
  rw [cost,cost,List.length_append,List.length_append] at b
  unfold rest
  apply Nat.sub_le_sub_right
  by_contra! drops
  have loss := Nat.mul_le_mul_left (n^2) drops
  rw [Nat.mul_succ] at loss
  linarith only [loss,b,(Nat.mul_le_mul_left _ len).trans_lt cheap]

/-- When many states remain, some state cannot be avoided by a short word. -/
theorem singleton {t : ℕ} {v : List α} (h : Wait M t v)
    (big : n < 2*(states M v).card) : ∃ p, Hit M t {p} := by
  have small : ∃ p ∈ states M v, (block M v p).card ≤ 1 := by
    by_contra! large
    have L : ∑ _p ∈ states M v, 2 ≤ ∑ p ∈ states M v, (block M v p).card :=
      sum_le_sum large
    have eq : n = ∑ p ∈ states M v, (block M v p).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := fun x => M.evalFrom x v)
        (fun x _ => mem_image_of_mem _ (mem_univ x))
    rw [sum_const,smul_eq_mul,← eq] at L
    omega
  obtain ⟨p,hp,one⟩ := small
  obtain ⟨x,_,hx⟩ := h.hit hp [] (Nat.zero_le _)
  refine ⟨x,?_⟩
  intro z hz
  obtain ⟨y,hy,Y⟩ := h.hit hp z hz
  exact ⟨y,hy,mem_singleton.mpr (card_le_one_iff.mp one Y hx)⟩

theorem uniform_drop (hs : Sync M) (sc : Strong α Q M)
    {q : ℕ} {v : List α} (best : Opt M q v)
    (big : n < 2*(states M v).card) {r : ℕ} (short : q*r < n) (lt : r < n) :
    ∃ w : List α, w.length ≤ r*n ∧ (states M w).card + r ≤ n := by
  have cheap : q*(r*n) < n^2 := by
    rw [← mul_assoc,sq]
    exact Nat.mul_lt_mul_of_pos_right short (by omega)
  obtain ⟨p,hit⟩ := singleton (wait best cheap) big
  have eq : states M [] = univ := by simp [states,run]
  have hn : r < (states M []).card := by rwa [eq,card_univ]
  have hh : (states M [] ∩ {p}).Nonempty := by simp [eq]
  rcases CernyFootprint.phase hs sc hn hh with ⟨l,len,low⟩|⟨w,len,zero⟩
  · simpa only [List.length_nil,List.nil_append,eq,card_univ,Nat.add_zero] using
      (show ∃ l : List α, l.length ≤ r*(n+([] : List α).length) ∧
        (states M ([]++l)).card+r ≤ (states M []).card from ⟨l,len,low⟩)
  · obtain ⟨x,hx,hp⟩ := hit w (by simpa using len)
    have non := card_pos.mpr (show (states M w ∩ {p}).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hp⟩⟩)
    rw [eq,univ_inter,card_singleton] at zero
    omega

/-- Insert an arbitrary price P afterward; for fixed P, the error on the right-hand side is quadratic. -/
theorem new_cap (hs : Sync M) (sc : Strong α Q M)
    {q : ℕ} {v : List α} (best : Opt M q v)
    (big : n < 2*(states M v).card) (P : ℕ) :
    value M P + (n-1)/q*n^2 ≤ n^3 + P*n^2 := by
  let r := (n-1)/q
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have lt : r < n := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have short : q*r < n := lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨w,len,drop⟩ := uniform_drop hs sc best big short lt
  have low := lower M P w
  unfold cost at low
  have time' := len.trans (Nat.mul_le_mul_right n lt.le)
  change value M P + r*n^2 ≤ _
  linarith only [low,Nat.mul_le_mul_left (n^2) drop,Nat.mul_le_mul_left P time']

attribute [local instance] Sample.inst Sample.eqQ

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}
variable {a : ℕ → Sample.{u,v}} {f : ℕ → ℝ}

noncomputable def boundary (f : ℕ → ℝ) := ⨆ i, f i

theorem bounded (h : Limit F a f) : BddAbove (Set.range f) :=
  ⟨1,by rintro _ ⟨i,rfl⟩; exact (h.unit i).2⟩

theorem convergence (h : Limit F a f) : Tendsto f atTop (𝓝 (boundary f)) :=
  tendsto_atTop_ciSup h.mono (bounded h)

theorem below (h : Limit F a f) (i : ℕ) : f i ≤ boundary f :=
  le_ciSup (bounded h) i

/-- Compression down to σn states is achievable with an arbitrarily small cubic
    coefficient; the ε on the right-hand side also absorbs integer rounding. -/
def Reachable (a : ℕ → Sample.{u,v}) (σ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ w : List (a k).α,
    (w.length:ℝ) ≤ ε*((a k).size:ℝ)^3 ∧
      ((states (a k).M w).card:ℝ) ≤ (σ+ε)*(a k).size

private theorem fee_le (s : Sample.{u,v}) (i : ℕ) (w : List s.α) :
    s.profile i * (s.size:ℝ)^3 ≤
      (2:ℝ)^i * w.length + (s.size:ℝ)^2*(states s.M w).card := by
  have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
  rw [Sample.profile,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast lower s.M (2^i) w

private theorem fee_eq (s : Sample.{u,v}) (i : ℕ) {w : List s.α} (h : Opt s.M (2^i) w) :
    s.profile i * (s.size:ℝ)^3 =
      (2:ℝ)^i * w.length + (s.size:ℝ)^2*(states s.M w).card := by
  have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
  rw [Sample.profile,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast h.eq.symm

/-- The inequality includes the endpoint σ = sup f; send the automaton size to the limit first. -/
theorem threshold (h : Limit F a f) (σ : ℝ) :
    Reachable a σ ↔ boundary f ≤ σ := by
  constructor
  · intro reach
    apply ciSup_le
    intro i
    apply le_of_forall_pos_le_add
    intro ε pos
    let d := ε/((2:ℝ)^i+1)
    have eq : 2^i*d+(σ+d) = σ+ε := by unfold d; field_simp; ring
    apply le_of_tendsto (h.lim i)
    filter_upwards [reach d (by unfold d; positivity)] with k hk
    obtain ⟨w,len,rank⟩ := hk
    let s := a k
    have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
    apply le_of_mul_le_mul_right _ (pow_pos hn 3)
    refine (fee_le s i w).trans ?_
    rw [← eq]
    change (w.length:ℝ) ≤ d*(s.size:ℝ)^3 at len
    change ((states s.M w).card:ℝ) ≤ (σ+d)*s.size at rank
    linarith only [mul_le_mul_of_nonneg_left len (show (0:ℝ) ≤ 2^i by positivity),
      mul_le_mul_of_nonneg_left rank (sq_nonneg (s.size:ℝ))]
  · intro enough ε pos
    obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one pos (show (1:ℝ)/2 < 1 by norm_num)
    rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at hi
    have slack : f i < σ+ε := lt_of_le_of_lt ((below h i).trans enough) (by linarith)
    filter_upwards [(h.lim i).eventually_lt_const slack] with k hk
    let s := a k
    obtain ⟨w,hw⟩ := optimum s.M (2^i)
    have eq := fee_eq s i hw
    have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
    change s.profile i < σ+ε at hk
    refine ⟨w,?_,?_⟩
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^i by positivity)
      linarith only [eq,mul_le_mul_of_nonneg_right (s.range i).2 (pow_pos hn 3).le,
        mul_le_mul_of_nonneg_right hi.le (pow_pos hn 3).le,
        show (0:ℝ) ≤ (s.size:ℝ)^2*(states s.M w).card by positivity]
    · apply le_of_mul_le_mul_left _ (pow_pos hn 2)
      change (s.size:ℝ)^2 * (states s.M w).card ≤ (s.size:ℝ)^2 * ((σ+ε)*s.size)
      linarith only [eq,mul_le_mul_of_nonneg_right hk.le (pow_pos hn 3).le,
        show (0:ℝ) ≤ 2^i*w.length by positivity]

private theorem squeeze (s : Sample.{u,v}) {i : ℕ} {w : List s.α}
    (h : Opt s.M (2*2^i) w) :
    (2*s.profile i - s.profile (i+1))*s.size ≤ ((states s.M w).card:ℝ) ∧
      ((states s.M w).card:ℝ) ≤ s.profile (i+1)*s.size := by
  rw [← pow_succ'] at h
  have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
  have eq := fee_eq s (i+1) h
  rw [pow_succ' (2:ℝ) i] at eq
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [eq,fee_le s i w]
  · apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [eq,show (0:ℝ) ≤ 2^i*w.length by positivity]

/-- The right endpoint of the limit is also the iterated limit of rank ratios of arbitrarily chosen optimal words at each stage. -/
theorem ranks (h : Limit F a f) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ k in atTop, ∀ w : List (a k).α, Opt (a k).M (2*2^i) w →
      (boundary f-ε)*(a k).size < ((states (a k).M w).card:ℝ) ∧
        ((states (a k).M w).card:ℝ) < (boundary f+ε)*(a k).size := by
  filter_upwards [(convergence h).eventually_const_lt
    (show boundary f-ε/2 < boundary f by linarith)] with i hi
  have low : boundary f-ε < 2*f i - f (i+1) := by linarith only [hi,below h (i+1)]
  have up : f (i+1) < boundary f+ε := by linarith only [pos,below h (i+1)]
  filter_upwards [(((h.lim i).const_mul 2).sub (h.lim (i+1))).eventually_const_lt low,
    (h.lim (i+1)).eventually_lt_const up] with k l u
  intro w hw
  have hn : (0:ℝ) < (a k).size := by exact_mod_cast (a k).pos
  exact ⟨(mul_lt_mul_of_pos_right l hn).trans_le (squeeze (a k) hw).1,
    (squeeze (a k) hw).2.trans_lt (mul_lt_mul_of_pos_right u hn)⟩

private theorem convert_cap (s : Sample.{u,v}) (sc : Strong _ _ s.M) {q : ℕ} (hq : 0 < q)
    {v : List s.α} (best : Opt s.M q v) (big : s.size < 2*(states s.M v).card) (i : ℕ) :
    (q:ℝ)*s.profile i + 1 ≤ q + (q:ℝ)*(1+(2:ℝ)^i)*(s.size:ℝ)⁻¹ := by
  let r := (s.size-1)/q
  have ceil : s.size ≤ q*(r+1) := by
    have a := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self r)
    rw [mul_comm] at a
    change s.size - 1 < q*(r+1) at a
    omega
  have cap : value s.M (2^i) + r*s.size^2 ≤ s.size^3 + 2^i*s.size^2 :=
    new_cap s.sync sc best big _
  have up : q*value s.M (2^i) + s.size^3 ≤ q*s.size^3 + q*(1+2^i)*s.size^2 := by
    linarith only [Nat.mul_le_mul_left q cap,Nat.mul_le_mul_right (s.size^2) ceil]
  have hn : 0 < (s.size:ℝ) := by exact_mod_cast s.pos
  have real : (q:ℝ)*value s.M (2^i) + (s.size:ℝ)^3 ≤
      (q:ℝ)*(s.size:ℝ)^3 + (q:ℝ)*(1+(2:ℝ)^i)*(s.size:ℝ)^2 := by exact_mod_cast up
  unfold Sample.profile
  field_simp
  linarith only [real]

/-- If at some stage optimal words exceed half the states by a positive fraction, that single stage constrains all subsequent ones. -/
theorem penalty (h : Limit Strong a f) {i : ℕ} (high : 1/2 < 2*f i - f (i+1)) :
    (2:ℝ)^(i+1)*boundary f + 1 ≤ 2^(i+1) := by
  have pos : (0:ℝ) < 2^(i+1) := by positivity
  have upper : boundary f ≤ ((2:ℝ)^(i+1)-1)/2^(i+1) := by
    apply ciSup_le
    intro j
    have tail : Tendsto (fun k => ((a k).size:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp h.size).inv_tendsto_atTop
    have strong : (2:ℝ)^(i+1)*f j + 1 ≤ 2^(i+1) + 2^(i+1)*(1+2^j)*0 := by
      apply le_of_tendsto_of_tendsto (((h.lim j).const_mul _).add tendsto_const_nhds)
        (tendsto_const_nhds.add (tail.const_mul _))
      filter_upwards [(((h.lim i).const_mul 2).sub (h.lim (i+1))).eventually_const_lt high] with k low
      obtain ⟨w,hw⟩ := optimum (a k).M (2*2^i)
      have hn : 0 < ((a k).size:ℝ) := by exact_mod_cast (a k).pos
      have high' := (mul_lt_mul_of_pos_right low hn).trans_le (squeeze (a k) hw).1
      have large : (a k).size < 2*(states (a k).M w).card := by
        have real : ((a k).size:ℝ) < 2*(states (a k).M w).card := by linarith only [high']
        exact_mod_cast real
      rw [← pow_succ'] at hw
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        convert_cap (a k) (h.mem k) (by positivity : 0 < 2^(i+1)) hw large j
    rw [le_div_iff₀ pos]
    linarith only [strong]
  rw [le_div_iff₀ pos] at upper
  linarith only [upper]

/-- Rule out limits with right endpoint 1; positivity of the initial value is not needed. -/
theorem strict (h : Limit Strong a f) : boundary f < 1 := by
  by_contra! hi
  obtain ⟨i,big⟩ := ((convergence h).eventually_const_lt
    (show 3/4 < boundary f by linarith)).exists
  have b := penalty h (show 1/2 < 2*f i - f (i+1) by linarith [(h.unit (i+1)).2])
  linarith only [b,mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2^(i+1) by positivity)]

/-- If examples with a positive cubic coefficient exist, the left endpoint of reachable rank ratios lies in the open interval (0,1). -/
theorem interior (bad : ¬ Subcubic All.{u,v}) :
    ∃ (a : ℕ → Sample.{u,v}) (f : ℕ → ℝ), Limit Strong a f ∧
      0 < f 0 ∧ 0 < boundary f ∧ boundary f < 1 ∧
      ∀ σ : ℝ, Reachable a σ ↔ boundary f ≤ σ := by
  obtain ⟨a,f,h,pos⟩ := extract (mt reduction bad)
  exact ⟨a,f,h,pos,pos.trans_le (below h 0),strict h,threshold h⟩

end CernyPriceRank
