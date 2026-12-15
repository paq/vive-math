module

public import Cerny.RankWindows

/-!
# Minimum images when a subcubic bound fails

Fix a merge time specified by a single positive constant. Unless the degree and
rank variation can be made arbitrarily small, expansion succeeds to arbitrary depth.
-/

@[expose] public section

namespace CernySparseCore

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyFixedDepth CernyRankWindows
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] {M : DFA α Q}
variable {a b c j t N : ℕ}

/-- An automaton that fails the cubic coefficient 1/j. -/
def Slow (M : DFA α Q) (j : ℕ) : Prop :=
  ¬ ∃ w : List α, j*w.length ≤ Fintype.card Q^3 ∧ ∃ z, ∀ x, M.evalFrom x w = z

variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

def Unbounded (j : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (α : Type u) (Q : Type v) (_ : Fintype Q) (M : DFA α Q),
    F α Q M ∧ Sync M ∧ N ≤ Fintype.card Q ∧ Slow M j

/-- a is the merge-time denominator, b is the precision, and c is the denominator of the lower bound on the image-selection time. -/
def Witness (j a b c N : ℕ) : Prop :=
  ∃ (α : Type u) (Q : Type v) (_ : Fintype Q) (_ : DecidableEq Q) (M : DFA α Q),
    F α Q M ∧ Sync M ∧ N ≤ Fintype.card Q ∧ Slow M j ∧
    ∃ t w, Minimum M t w ∧ Fintype.card Q^2/c ≤ t ∧
      b*(Fintype.card Q+t) ≤ Fintype.card Q^2 ∧ Stable M t b ∧
      Fintype.card Q < j*(states M w).card ∧
      ∀ x, b*(graph M (Subtype.val : ↥(states M w) → Q) (Fintype.card Q^2/a) x).card <
        Fintype.card Q

variable {F}

omit [Fintype Q] in
theorem slow_of_failure (bad : ¬ Subcubic F) : ∃ j, 0 < j ∧ Unbounded F j := by
  unfold Subcubic at bad
  push Not at bad
  obtain ⟨ε,pos,bad⟩ := bad
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  have jp : (0:ℝ) < j := lt_trans (by positivity) hj
  refine ⟨j,by exact_mod_cast jp,?_⟩
  intro N
  obtain ⟨α,Q,inst,M,mem,hs,big,no⟩ := bad N
  refine ⟨α,Q,inst,M,mem,hs,big,?_⟩
  rintro ⟨w,len,z,hz⟩
  have fee : (j:ℝ)*w.length ≤ (Fintype.card Q:ℝ)^3 := by exact_mod_cast len
  have cap : (w.length:ℝ) ≤ ε * (Fintype.card Q:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ jp
    linarith only [fee, mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp hj.le)
      (show 0 ≤ (Fintype.card Q:ℝ)^3 by positivity)]
  obtain ⟨x,hx⟩ := no w cap z
  exact hx (hz x)

theorem stable_mono [DecidableEq Q] (h : Stable M t c) (le : b ≤ c) : Stable M t b :=
  (Nat.mul_le_mul le (Nat.sub_le_sub_right (CernyRankClock.deficit_mono M
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 2))) _)).trans h

omit [Fintype Q] in
/-- Increasing b does not change the merge-time denominator a.
    Moreover, for each fixed b, arbitrarily large examples occur at the same
    positive lower bound on time. -/
theorem obstruction_at (hj : 0 < j) (conn : CernyRankClock.Connected F)
    (bad : Unbounded F j) :
    ∃ a, 0 < a ∧ ∀ b, 0 < b → ∃ c, 0 < c ∧ ∀ N, Witness F j a b c N := by
  by_contra! nope
  have miss (a : ℕ) : ∃ b, 0 < b ∧
      ∀ c, 0 < c → ∃ N, 0 < a → ¬ Witness F j a b c N := by
    by_cases ha : 0 < a
    · obtain ⟨b,hb,fail⟩ := nope a ha
      exact ⟨b,hb,fun c hc => (fail c hc).imp fun _ h _ => h⟩
    · exact ⟨1,by decide,fun _ _ => ⟨0,fun h => (ha h).elim⟩⟩
  choose b hb miss using miss
  let B (a : ℕ) := max a (b a)
  have hB (a) : 0 < B a := (hb a).trans_le (le_max_right _ _)
  obtain ⟨c,hc,alt⟩ := alternative.{u,v} hj hB
  have cp : 0 < c := by omega
  choose N bound using fun a => miss a c cp
  let I := range (2*c+1)
  obtain ⟨α,Q,inst,M,mem,hs,size,slow⟩ := bad (max (2*c) (I.sup N))
  let n := Fintype.card Q
  obtain ⟨large,big⟩ := max_le_iff.mp size
  obtain ⟨t,lo,_,all⟩ := (alt M (by omega) hs (conn M mem hs)).resolve_left slow
  obtain ⟨w,best⟩ := minimum M t
  obtain ⟨rank,a,ha,time,steady,small⟩ := all w best
  have ha' : a ≤ 2*c := by
    have hn : 0 < n := CernyRankClock.card_pos M
    have r := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_of_le lo)
    have h : n^2 ≤ 2*c*(n+t) := by
      change n^2 < (t+1)*c at r
      linarith only [r,Nat.mul_le_mul_left c hn, Nat.zero_le (c*t)]
    exact (le_max_left a (b a)).trans (Nat.le_of_mul_le_mul_right
      (time.trans h) (by omega : 0 < n+t))
  have m : a ∈ I := mem_range.mpr (by omega)
  have ba : b a ≤ B a := le_max_right _ _
  exact bound a ha ⟨α,Q,inst,_,M,mem,hs,(le_sup m (f := N)).trans big,slow,t,w,best,lo,
    (Nat.mul_le_mul_right _ ba).trans time,stable_mono steady ba,rank,
    fun x => (Nat.mul_le_mul_right _ ba).trans_lt (small x)⟩

omit [Fintype Q] in
theorem obstruction (conn : CernyRankClock.Connected F) (bad : ¬ Subcubic F) :
    ∃ j a, 0 < j ∧ 0 < a ∧ ∀ b, 0 < b → ∃ c, 0 < c ∧ ∀ N, Witness F j a b c N := by
  obtain ⟨j,hj,slow⟩ := slow_of_failure bad
  obtain ⟨a,ha,w⟩ := obstruction_at hj conn slow
  exact ⟨j,a,hj,ha,w⟩

section Paths

variable {X : Type*} [Fintype X] {ι : X → Q} {p q : Q} {A H L d : ℕ}
variable {W : Finset (List α)} {U : Finset (Q × Q)} {R : Q → Q → Prop}

/-- A merge path whose step cost is at most A and whose pair satisfies R at
    every checkpoint, including the initial pair but not after merging. -/
inductive Route (M : DFA α Q) (A : ℕ) (R : Q → Q → Prop) : Q → Q → Prop
  | done (x : Q) : Route M A R x x
  | step (x y : Q) (w : List α) (short : w.length ≤ A) (inside : R x y)
      (later : Route M A R (M.evalFrom x w) (M.evalFrom y w)) : Route M A R x y

omit [Fintype Q] in
/-- The shortest merge distance drops by at most A per step, with no restriction on increases. -/
theorem crossing (r : Route M A R p q) (hard : ¬ Merges M L p q) :
    ∃ x y, R x y ∧ ¬ Merges M L x y ∧ Merges M (L+A) x y := by
  induction r with
  | done x => exact (hard (Merges.refl _ _ _)).elim
  | step x y w short inside _ ih =>
    by_cases after : Merges M L (M.evalFrom x w) (M.evalFrom y w)
    · exact ⟨x,y,inside,hard,after.prepend w (by omega)⟩
    · exact ih after

omit [Fintype Q] in
theorem count_crossings (route : Route M A R p q) (hard : ¬ Merges M H p q)
    (time : L*A ≤ H) {E : Finset (Q × Q)}
    (cover : ∀ x y, R x y → x ≠ y → Merges M H x y → (x,y) ∈ E) : L ≤ E.card := by
  have ex (i : Fin L) : ∃ x y, R x y ∧ ¬ Merges M (i.val*A) x y ∧
      Merges M (i.val*A+A) x y :=
    crossing route (fun h => hard (h.mono ((Nat.mul_le_mul_right _ i.isLt.le).trans time)))
  choose x y good low high using ex
  have sep (i j : Fin L) (lt : i < j) (eq : (x i,y i) = (x j,y j)) : False := by
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    have h := high i
    rw [e,f] at h
    exact low j (h.mono (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt))
  let g (i : Fin L) := (x i,y i)
  have inj : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (sep i j lt e).elim
    · rfl
    · exact (sep j i gt e.symm).elim
  have sub : univ.image g ⊆ E := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    refine cover _ _ (good i) (fun h => low i (by rw [h]; exact Merges.refl _ _ _))
      ((high i).mono ?_)
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right A i.isLt).trans time
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub

/-- Both states appear in the same image; merely belonging to the union of images is not enough. -/
def Together (M : DFA α Q) (ι : X → Q) (W : Finset (List α)) (p q : Q) :=
  ∃ w ∈ W, ∃ x y, M.evalFrom (ι x) w = p ∧ M.evalFrom (ι y) w = q

omit [Fintype Q] in
/-- The path of a pair may be arbitrarily long. If it stays within the family
    of short images together with an exceptional set U, the number of distance
    bands crossed is bounded by the number of such state pairs. -/
theorem escape (route : Route M A (fun x y => Together M ι W x y ∨ (x,y) ∈ U) p q)
    (hard : ¬ Merges M H p q) (time : L*A ≤ H)
    (short : ∀ w ∈ W, w.length+H ≤ t)
    (sparse : ∀ x, (graph M ι t x).card ≤ d) :
    L ≤ W.card * Fintype.card X * d + U.card := by
  classical
  let G := (univ : Finset X).sigma (graph M ι t)
  let f (z : List α × (Σ _ : X, X)) :=
    (M.evalFrom (ι z.2.1) z.1, M.evalFrom (ι z.2.2) z.1)
  let E := (W ×ˢ G).image f
  have cover (x y) (hr : Together M ι W x y ∨ (x,y) ∈ U)
      (ne : x ≠ y) (hit : Merges M H x y) : (x,y) ∈ E ∪ U := by
    rcases hr with ⟨w,hw,i,k,rfl,rfl⟩ | outside
    · apply mem_union_left
      refine mem_image.mpr ⟨(w,⟨i,k⟩),mem_product.mpr ⟨hw, mem_sigma.mpr
        ⟨mem_univ _,mem_graph.mpr ⟨fun h => ne (by change k = i at h; rw [h]),hit.prepend w (short _ hw)⟩⟩⟩,rfl⟩
    · exact mem_union_right _ outside
  have cost : G.card ≤ Fintype.card X * d := by
    simpa only [G,card_sigma,sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun x _ => sparse x))
  have e : E.card ≤ W.card * Fintype.card X * d := by
    refine card_image_le.trans ?_
    rw [card_product,mul_assoc]
    exact Nat.mul_le_mul_left _ cost
  exact (count_crossings route hard time cover).trans
    ((card_union_le E U).trans (Nat.add_le_add_right e _))

end Paths

variable {X : Type*} [Fintype X] {ι : X → Q} {p q : Q} {A H d : ℕ}
variable {W : Finset (List α)} {U : Finset (Q × Q)}

omit [Fintype Q] in
theorem route_short (route : Route M A (Together M ι W) p q)
    (time : (W.card * Fintype.card X * d+1)*A ≤ H)
    (short : ∀ w ∈ W, w.length+H ≤ t)
    (sparse : ∀ x, (graph M ι t x).card ≤ d) : Merges M H p q := by
  by_contra hard
  have h : Route M A (fun x y => Together M ι W x y ∨ (x,y) ∈ (∅ : Finset (Q × Q))) p q := by
    simpa using route
  have := escape h hard time short sparse
  simp at this

omit [Fintype Q] in
/-- If every pair can merge via the prescribed images, either the state count or the route cost has a lower bound. -/
theorem route_limit (x : X)
    (all : ∀ y, Route M A (Together M ι W) (ι x) (ι y))
    (short : ∀ w ∈ W, w.length+H ≤ t) (ht : H ≤ t)
    (sparse : ∀ z, (graph M ι t z).card ≤ d)
    (count : d+1 < Fintype.card X) :
    H < (W.card * Fintype.card X * d+1)*A := by
  classical
  by_contra! cost
  have sub : univ.erase x ⊆ graph M ι t x := by
    intro y hy
    exact mem_graph.mpr ⟨(mem_erase.mp hy).1, (route_short (all y) cost short sparse).mono ht⟩
  have few := (card_le_card sub).trans (sparse x)
  rw [card_erase_of_mem (mem_univ _),card_univ] at few
  omega

/-- One may restrict steps to words returning strictly into X each time. -/
def Loops (M : DFA α Q) (ι : X → Q) (A : ℕ) (x y : X) :=
  ∃ k : ℕ, ∃ f : Fin k → X → X, (∀ i, CernyWeightedGrowth.Returns M ι A (f i)) ∧
    (List.ofFn f).foldl (fun z g => g z) x = (List.ofFn f).foldl (fun z g => g z) y

omit [Fintype Q] [Fintype X] in
theorem loop_route {x y : X} (merge : Loops M ι A x y) :
    Route M A (Together M ι {[]}) (ι x) (ι y) := by
  obtain ⟨k,f,steps,last⟩ := merge
  induction k generalizing x y with
  | zero =>
    simp only [List.ofFn_zero,List.foldl_nil] at last
    rw [last]
    exact Route.done _
  | succ k ih =>
    obtain ⟨w,short,act⟩ := steps 0
    refine Route.step _ _ w short ⟨[],mem_singleton_self _,x,y,rfl,rfl⟩ ?_
    rw [act x,act y]
    rw [List.ofFn_succ,List.foldl_cons,List.foldl_cons] at last
    exact ih (fun i => f i.succ) (fun i => steps i.succ) last

omit [Fintype Q] in
theorem loop_limit (x : X) (all : ∀ y, Loops M ι A x y)
    (sparse : ∀ z, (graph M ι t z).card ≤ d) (count : d+1 < Fintype.card X) :
    t < (Fintype.card X*d+1)*A := by
  simpa using route_limit (H := t) x (fun y => loop_route (all y))
    (by simp) le_rfl sparse count

section Scales

/-- A different set of K images may be chosen for each partner, with no bound on the number of segments used to merge. -/
def FewImages (M : DFA α Q) (ι : X → Q) (t K : ℕ) :=
  ∃ x : X, ∃ Y : Finset X, Fintype.card Q ≤ K*Y.card ∧
    ∀ y ∈ Y, ∃ W : Finset (List α), W.card ≤ K ∧
      (∀ w ∈ W, w.length ≤ K*(Fintype.card Q+t)) ∧
      Route M K (Together M ι W) (ι x) (ι y)

variable {K n : ℕ}

private theorem budget (ha : 0 < a)
    (large : b ≤ n) (scale : 4*a*K^2 ≤ b) :
    (K*n*(n/b)+1)*K ≤ n^2/(2*a) := by
  have bd := Nat.mul_div_le n b
  have h : 2*(K*n*(n/b)+1)*K*(2*a) ≤ 2*n^2 := by
    have base := Nat.mul_le_mul_right (n*(n/b)) scale
    have floor := Nat.mul_le_mul_left n bd
    have low : 4*a*K ≤ n^2 :=
      ((show 4*a*K ≤ 4*a*K^2 by
        exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) K)).trans scale).trans
          (large.trans (Nat.le_self_pow (by decide) n))
    linarith only [base,floor,low]
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2*a)).mpr (by linarith only [h])

theorem few_images_impossible (ha : 0 < a) (hk : 0 < K)
    (scale : 4*a*K^2 ≤ b) (hm : Fintype.card X ≤ Fintype.card Q)
    (early : b*(Fintype.card Q+t) ≤ Fintype.card Q^2)
    (sparse : ∀ x, b*(graph M ι (Fintype.card Q^2/a) x).card < Fintype.card Q) :
    ¬ FewImages M ι t K := by
  classical
  rintro ⟨x,Y,many,routes⟩
  let n := Fintype.card Q
  let H := n^2/(2*a)
  let d := n/b
  have hn : 0 < n := CernyRankClock.card_pos M
  have big : b ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [← sq]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans early
  have bp : 0 < b := lt_of_lt_of_le (by positivity) scale
  have ak : 2*a*K ≤ b := by
    have le := Nat.mul_le_mul_left (2*a) (Nat.le_self_pow (by decide : 2 ≠ 0) K)
    linarith only [scale,le,Nat.zero_le (a*K^2)]
  have short : K*(n+t) ≤ H :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*a)).mpr (by
      change b*(n+t) ≤ n^2 at early
      linarith only [Nat.mul_le_mul_right (n+t) ak,early])
  have twice : H+H ≤ n^2/a :=
    (Nat.le_div_iff_mul_le ha).mpr (by unfold H; linarith only [Nat.mul_div_le (n^2) (2*a)])
  have bound (z) : (graph M ι (n^2/a) z).card ≤ d := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    rw [mul_comm]
    exact (sparse z).le
  have sub : Y ⊆ insert x (graph M ι (n^2/a) x) := by
    intro y hy
    by_cases eq : y = x
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨W,size,cheap,route⟩ := routes y hy
    have cost : (W.card*Fintype.card X*d+1)*K ≤ H :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right d (Nat.mul_le_mul size hm)) _)).trans
          (budget ha big scale)
    have hit := route_short route cost
      (fun w hw => (Nat.add_le_add_right ((cheap w hw).trans short) H).trans twice) bound
    exact mem_insert.mpr (Or.inr (mem_graph.mpr
      ⟨eq,hit.mono ((Nat.le_add_right _ _).trans twice)⟩))
  have small : Y.card ≤ d+1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (bound x) _))
  have four : 4*K ≤ b := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) K
    linarith only [h,scale,Nat.mul_le_mul_right (K^2) ha]
  have a₁ := Nat.mul_le_mul_right d four
  have a₂ : b*d ≤ n := Nat.mul_div_le _ _
  change n ≤ K*Y.card at many
  linarith only [a₁,a₂,big,many,Nat.mul_le_mul_left K small,hn,four]

/-- For each fixed ratio, choose the number of allowed images and step cost K.
    Only cases where the minimum image rank is large and stable are considered. -/
def BoundedRoutes (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop) :=
  ∀ j : ℕ, 0 < j → ∃ K N : ℕ, 0 < K ∧
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → ∀ t w,
      Minimum M t w → Fintype.card Q < j*(states M w).card →
      K*(Fintype.card Q+t) ≤ Fintype.card Q^2 → Stable M t K →
      FewImages M (Subtype.val : ↥(states M w) → Q) t K

omit [Fintype Q] [Fintype X] in
theorem subcubic_routes (conn : CernyRankClock.Connected F) (h : BoundedRoutes F) :
    Subcubic F := by
  by_contra no
  obtain ⟨j,a,hj,ha,fail⟩ := obstruction conn no
  obtain ⟨K,N,hk,ok⟩ := h j hj
  let b := 4*a*K^2
  have le : K ≤ b := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨c,_,result⟩ := fail b (hk.trans_le le)
  obtain ⟨α,Q,inst,eq,M,mem,hs,large,_,t,w,best,_,early,steady,rank,sparse⟩ := result N
  refine few_images_impossible ha hk (le_refl b) ?_ early sparse
    (ok M mem hs large t w best rank ((Nat.mul_le_mul_right _ le).trans early)
      (stable_mono steady le))
  exact Fintype.card_le_of_injective _ Subtype.val_injective

end Scales

end CernySparseCore
