module

public import Cerny.PriceRank

/-!
# Arbitrary products of words chosen at different prices

Fix the image of a word at price p. Words chosen at another price 2^(i+1) can be used
up to 2^i/p times simultaneously for all i in a given interval.
The order of factors in the product is arbitrary, and connecting words may be inserted.
-/

@[expose] public section

namespace CernyCascade

open Finset CernyRanks CernyReturn CernyFixedDepth CernyFixedReduction
open CernyScale CernyPriceRank CernyPriceLimit Filter
open scoped Classical Topology

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {p L H A k : ℕ} {u w : List α}
local notation "n" => Fintype.card Q

/-- Words inserted before and after optimal words may use at most A n² steps in total. -/
def Product (M : DFA α Q) (p L H A : ℕ) (w : List α) :=
  ∃ (k : ℕ) (s : Fin k → Fin H) (v z : Fin k → List α) (b : List α),
    w = b ++ (List.ofFn fun l => v l ++ z l).flatten ∧
    b.length + (∑ l, (z l).length) ≤ A*n^2 ∧
    (∀ l, Opt M (2*2^(L+(s l).val)) (v l)) ∧
    ∀ i : Fin H, p*(univ.filter fun l => s l = i).card ≤ 2^(L+i.val)

theorem stack (p q : ℕ) (I : Finset (Fin k)) (v : Fin k → List α)
    (copies : p*I.card ≤ q) (best : ∀ l ∈ I, Opt M (2*q) (v l)) :
    value M q + p*(∑ l ∈ I, (v l).length) ≤ value M (2*q) := by
  by_cases hi : I.Nonempty
  · obtain ⟨l,hl,top⟩ := exists_max_image I (fun l => (v l).length) hi
    have upper := sum_le_sum (s := I) (f := fun t => (v t).length)
      (g := fun _ => (v l).length) top
    rw [sum_const,smul_eq_mul] at upper
    refine le_trans (Nat.add_le_add_left (le_trans (Nat.mul_le_mul_left p upper) ?_) _)
      (best l hl).length
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ copies
  · simpa only [not_nonempty_iff_eq_empty.mp hi,sum_empty,mul_zero,add_zero] using
      value_mono M (Nat.le_mul_of_pos_left q (by decide : 0 < 2))

theorem blocks (s : Fin k → Fin H) (v : Fin k → List α)
    (best : ∀ l, Opt M (2*2^(L+(s l).val)) (v l))
    (copies : ∀ i : Fin H, p*(univ.filter fun l => s l = i).card ≤ 2^(L+i.val)) :
    value M (2^L) + p*(∑ l, (v l).length) ≤ value M (2^(L+H)) := by
  let V i := value M (2^(L+i))
  have one (i : Fin H) : V i.val + p*(∑ l with s l = i, (v l).length) ≤ V (i.val+1) := by
    dsimp [V]
    rw [← add_assoc,pow_succ']
    exact stack _ _ _ _ (copies i) (fun l hl => (mem_filter.mp hl).2 ▸ best l)
  have add := sum_le_sum (s := univ) (fun i _ => one i)
  have maps : ∀ l ∈ univ, s l ∈ univ := fun _ _ => mem_univ _
  rw [sum_add_distrib, ← mul_sum, sum_fiberwise_of_maps_to maps,
      Fin.sum_univ_eq_sum_range V,Fin.sum_univ_eq_sum_range (fun j => V (j+1))] at add
  have eq : (∑ i ∈ range H, V (i+1)) + V 0 = (∑ i ∈ range H, V i) + V H :=
    (sum_range_succ' V H).symm.trans (sum_range_succ V H)
  change V 0 + p*(∑ l, (v l).length) ≤ V H
  omega

theorem Product.length (h : Product M p L H A w) :
    value M (2^L) + p*w.length ≤ value M (2^(L+H)) + p*A*n^2 := by
  obtain ⟨k,s,v,z,b,rfl,cheap,best,copies⟩ := h
  rw [List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,List.length_append,sum_add_distrib]
  linarith only [blocks s v best copies,Nat.mul_le_mul_left p cheap]

/-- Leaves the first word untouched and bounds the rank drop across the entire interval at once. -/
theorem keep (base : Opt M p u) (h : Product M p L H A w) :
    value M (2^L) + n^2*((states M u).card - (states M (u++w)).card) ≤
      value M (2^(L+H)) + p*A*n^2 := by
  have b := base (u++w)
  rw [cost,cost,List.length_append] at b
  have le : (states M (u++w)).card ≤ (states M u).card := by
    rw [← states_append]
    exact run_le ..
  rw [Nat.mul_sub]
  linarith only [b,h.length,Nat.sub_add_cancel (Nat.mul_le_mul_left (n^2) le)]

/-- On an interval where the difference is uniformly positive, the optimal value can be improved in the reverse direction. -/
theorem improve (base : Opt M p u) (h : Product M p L H A w)
    {d : ℝ} (loss : d*n ≤ (states M u).card - ((states M (u++w)).card:ℝ)) :
    (value M (2^L):ℝ) + d*(n:ℝ)^3 ≤ value M (2^(L+H)) + (p:ℝ)*A*(n:ℝ)^2 := by
  have le : (states M (u++w)).card ≤ (states M u).card := by
    rw [← states_append]
    exact run_le ..
  have up : (value M (2^L):ℝ) + (n:ℝ)^2*((states M u).card - ((states M (u++w)).card:ℝ)) ≤
      value M (2^(L+H)) + (p:ℝ)*A*(n:ℝ)^2 := by exact_mod_cast keep base h
  linarith only [up,mul_le_mul_of_nonneg_left loss (sq_nonneg (n:ℝ))]

attribute [local instance] Sample.inst Sample.eqQ

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}
variable {a : ℕ → Sample.{u,v}} {f : ℕ → ℝ}

private theorem normalized (s : Sample.{u,v}) {u w : List s.α}
    (base : Opt s.M p u) (h : Product s.M p L H A w) {d : ℝ}
    (loss : d*s.size ≤ (states s.M u).card - ((states s.M (u++w)).card:ℝ)) :
    s.profile L + d ≤ s.profile (L+H) + ((p:ℝ)*A)*(s.size:ℝ)⁻¹ := by
  have hn : (0:ℝ) < s.size := by exact_mod_cast s.pos
  have e : (value s.M (2^L):ℝ) + d*(s.size:ℝ)^3 ≤
      value s.M (2^(L+H)) + (p:ℝ)*A*(s.size:ℝ)^2 := improve base h loss
  unfold Sample.profile
  field_simp
  linarith only [e]

/-- Keep p fixed; after choosing the starting level L, both the interval length H and the connection cost A can be chosen. -/
theorem stable (h : Limit F a f) {d : ℝ} (pos : 0 < d) :
    ∀ᶠ L in atTop, ∀ p H A : ℕ, ∀ᶠ k in atTop,
      ∀ u w : List (a k).α, Opt (a k).M p u → Product (a k).M p L H A w →
      ((states (a k).M u).card:ℝ) < (states (a k).M (u++w)).card + d*(a k).size := by
  filter_upwards [(convergence h).eventually_const_lt
    (show boundary f - d < boundary f by linarith)] with L close
  intro p H A
  have tail : Tendsto (fun k => ((a k).size:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp h.size).inv_tendsto_atTop
  have strict : f (L+H)+((p:ℝ)*A)*0 < f L + d := by linarith only [close,below h (L+H)]
  filter_upwards [Tendsto.eventually_lt ((h.lim (L+H)).add (tail.const_mul _))
    ((h.lim L).add tendsto_const_nhds) strict] with k bad
  intro u w base stack
  by_contra! drop
  exact bad.not_ge (normalized (a k) base stack (d := d) (by linarith only [drop]))

def Middle (M : DFA α Q) (δ : ℝ) (u : List α) :=
  δ*n ≤ ((states M u).card:ℝ) ∧ ((states M u).card:ℝ) ≤ (1-δ)*n

/-- Necessary condition when the subcubic bound fails: the ordering of right-multiplied words
    and the choice of connecting words can all be tested on the same automaton. -/
theorem obstruction (bad : ¬ Subcubic All.{u,v}) :
    ∃ (a : ℕ → Sample.{u,v}) (f : ℕ → ℝ) (δ : ℝ), Limit Strong a f ∧
      0 < f 0 ∧ 0 < δ ∧ ∀ᶠ j in atTop,
      ∀ d : ℝ, 0 < d → ∀ᶠ L in atTop, ∀ H A : ℕ, ∀ᶠ k in atTop,
      ∀ u : List (a k).α, Opt (a k).M (2*2^j) u →
        Middle (a k).M δ u ∧ ∀ w, Product (a k).M (2*2^j) L H A w →
        ((states (a k).M u).card:ℝ) < (states (a k).M (u++w)).card + d*(a k).size := by
  obtain ⟨a,f,h,pos,low,high,_⟩ := interior bad
  let δ := min (boundary f/2) ((1-boundary f)/2)
  have dp : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨a,f,δ,h,pos,dp,?_⟩
  filter_upwards [ranks h dp] with j middle
  intro d hd
  filter_upwards [stable h hd] with L small
  intro H A
  filter_upwards [middle,small (2*2^j) H A] with k mid keep
  intro u best
  obtain ⟨l,r⟩ := mid u best
  have den : 0 ≤ ((a k).size:ℝ) := Nat.cast_nonneg _
  refine ⟨⟨?_,?_⟩,fun w prod => keep u w best prod⟩
  · exact le_trans (mul_le_mul_of_nonneg_right
      (show δ ≤ boundary f-δ by linarith [show δ ≤ boundary f/2 from min_le_left ..]) den) l.le
  · exact r.le.trans (mul_le_mul_of_nonneg_right (by
      linarith [show δ ≤ (1-boundary f)/2 from min_le_right ..]) den)

/-- Open sufficient condition: removes the assumption that every level needs a uniform improvement,
    using several distant levels simultaneously instead. -/
def Test : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, ∃ j ≥ J, ∃ d : ℝ, 0 < d ∧ ∀ L₀ : ℕ,
    ∃ L ≥ L₀, ∃ H A N : ℕ,
      ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      Strong α Q M → Sync M → N ≤ Fintype.card Q →
      ∀ u, Opt M (2*2^j) u → Middle M δ u →
      ∃ w, Product M (2*2^j) L H A w ∧
        (d*(Fintype.card Q:ℝ) ≤ (states M u).card - ((states M (u++w)).card:ℝ))

theorem subcubic (test : Test.{u,v}) : Subcubic All.{u,v} := by
  by_contra bad
  obtain ⟨a,f,δ,h,_,dp,fail⟩ := obstruction bad
  obtain ⟨J,fromJ⟩ := eventually_atTop.mp fail
  obtain ⟨j,hj,d,hd,late⟩ := test δ dp J
  obtain ⟨L₀,fromL⟩ := eventually_atTop.mp (fromJ j hj d hd)
  obtain ⟨L,hL,H,A,N,rule⟩ := late L₀
  obtain ⟨k,hk,large⟩ := ((fromL L hL H A).and (h.size.eventually (eventually_ge_atTop N))).exists
  obtain ⟨u,best⟩ := optimum (a k).M (2*2^j)
  obtain ⟨mid,keep⟩ := hk u best
  obtain ⟨w,pay,loss⟩ := rule (a k).M (h.mem k) (a k).sync large u best mid
  have low : d*((a k).size:ℝ) ≤ (states (a k).M u).card - ((states (a k).M (u++w)).card:ℝ) :=
    loss
  linarith only [keep w pay,low]

end CernyCascade
