module

public import Cerny.FixedReduction

/-!
# Counting merge routes via images anchored at a single state

Each star specifies a short word u and a center x, and counts partners appearing simultaneously with xu.
We allow linearly many stars in the image size, and count pairs covered by no star separately.
-/

@[expose] public section

namespace CernyStarCover

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyFixedDepth CernyRankWindows CernySparseCore
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} {X : Type*} {M : DFA α Q} {ι : X → Q}
variable {A H t d L K a b n : ℕ} {p q : Q}
variable {W : Finset (X × List α)} {U : Finset (Q × Q)}

/-- The center of a single star is ι(x)u, specified by (x,u). -/
def Spoke (M : DFA α Q) (ι : X → Q) (W : Finset (X × List α)) (p q : Q) :=
  ∃ z ∈ W, ∃ y, M.evalFrom (ι z.1) z.2 = p ∧ M.evalFrom (ι y) z.2 = q

def Covered (M : DFA α Q) (ι : X → Q) (W : Finset (X × List α))
    (U : Finset (Q × Q)) (p q : Q) :=
  Spoke M ι W p q ∨ Spoke M ι W q p ∨ (p,q) ∈ U

variable [Fintype X]

/-- Accounting for orientation, each star has at most 2d short-merging pairs. -/
theorem escape (route : Route M A (Covered M ι W U) p q)
    (hard : ¬ Merges M H p q) (time : L*A ≤ H)
    (short : ∀ z ∈ W, z.2.length + H ≤ t)
    (sparse : ∀ x, (graph M ι t x).card ≤ d) :
    L ≤ 2*W.card*d + U.card := by
  classical
  let G := W.sigma fun z => graph M ι t z.1
  let f (r : Σ _ : X × List α, X) :=
    (M.evalFrom (ι r.1.1) r.1.2,M.evalFrom (ι r.2) r.1.2)
  let E := G.image f
  have one (x y) (inside : Spoke M ι W x y)
      (ne : x ≠ y) (hit : Merges M H x y) : (x,y) ∈ E := by
    obtain ⟨z,hz,i,rfl,rfl⟩ := inside
    refine mem_image.mpr ⟨⟨z,i⟩,mem_sigma.mpr ⟨hz,mem_graph.mpr ⟨?_,
      hit.prepend z.2 (short z hz)⟩⟩,rfl⟩
    intro eq
    change i = z.1 at eq
    exact ne (by rw [eq])
  have cover (x y) (inside : Covered M ι W U x y)
      (ne : x ≠ y) (hit : Merges M H x y) : (x,y) ∈ (E ∪ E.image Prod.swap) ∪ U := by
    rcases inside with direct | rev | outside
    · exact mem_union_left _ (mem_union_left _ (one x y direct ne hit))
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(y,x),one y x rev ne.symm hit.symm,rfl⟩))
    · exact mem_union_right _ outside
  have cost : E.card ≤ W.card*d := by
    refine card_image_le.trans ?_
    simpa only [G,card_sigma,sum_const,smul_eq_mul] using
      sum_le_sum (s := W) (fun z _ => sparse z.1)
  have count := count_crossings route hard time cover
  have le := (card_union_le E (E.image Prod.swap)).trans
    (Nat.add_le_add cost (card_image_le.trans cost))
  exact (count.trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (by rw [two_mul,add_mul]; exact le) _)

/-- No upper bound on the number of segments is required; pairs in the exception set U may also be revisited. -/
theorem short_route (route : Route M A (Covered M ι W U) p q)
    (fee : (2*W.card*d+U.card+1)*A ≤ H)
    (short : ∀ z ∈ W, z.2.length+H ≤ t)
    (sparse : ∀ x, (graph M ι t x).card ≤ d) : Merges M H p q := by
  by_contra hard
  exact (Nat.not_succ_le_self _) (escape route hard fee short sparse)

variable [Fintype Q]

/-- Stars and exceptions may be chosen per target pair; larger a shrinks the exception budget. -/
def Accessible (M : DFA α Q) (ι : X → Q) (a t K : ℕ) :=
  ∃ x : X, ∃ Y : Finset X, Fintype.card Q ≤ K*Y.card ∧
    ∀ y ∈ Y, ∃ (W : Finset (X × List α)) (U : Finset (Q × Q)),
      W.card ≤ K*Fintype.card Q ∧ (∀ z ∈ W, z.2.length ≤ K*(Fintype.card Q+t)) ∧
      4*a*K*U.card ≤ Fintype.card Q^2 ∧ Route M K (Covered M ι W U) (ι x) (ι y)

private theorem price {h e : ℕ} (ha : 0 < a)
    (large : b ≤ n) (scale : 16*a*K^2 ≤ b) (small : h ≤ K*n) (exc : 4*a*K*e ≤ n^2) :
    (2*h*(n/b)+e+1)*K ≤ n^2/(2*a) := by
  have floor := Nat.mul_div_le n b
  have main : 16*a*K^2*(n*(n/b)) ≤ n^2 :=
    (Nat.mul_le_mul_right _ scale).trans (by linarith only [Nat.mul_le_mul_left n floor])
  have base : 8*a*K ≤ n^2 := by
    have q : 8*a*K ≤ b := by
      linarith only [scale,Nat.mul_le_mul_left (8*a) (Nat.le_self_pow (by decide : 2 ≠ 0) K),
        Nat.zero_le (a*K^2)]
    exact q.trans (large.trans (Nat.le_self_pow (by decide) n))
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*a)).mpr
  linarith only [main,base,exc,Nat.mul_le_mul_right (a*K*(n/b)) small]

theorem scarce (ha : 0 < a) (hk : 0 < K) (scale : 16*a*K^2 ≤ b)
    (early : b*(Fintype.card Q+t) ≤ Fintype.card Q^2)
    (sparse : ∀ x, b*(graph M ι (Fintype.card Q^2/a) x).card < Fintype.card Q) :
    ¬ Accessible M ι a t K := by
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
    linarith only [scale,Nat.mul_le_mul_left (2*a) (Nat.le_self_pow (by decide : 2 ≠ 0) K),
      Nat.zero_le (a*K^2)]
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
    obtain ⟨W,U,size,cheap,exc,route⟩ := routes y hy
    have hit := short_route route (price ha big scale size exc)
      (fun z hz => (Nat.add_le_add_right ((cheap z hz).trans short) H).trans twice) bound
    exact mem_insert.mpr (Or.inr (mem_graph.mpr
      ⟨eq,hit.mono ((Nat.le_add_right _ _).trans twice)⟩))
  have small : Y.card ≤ d+1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (bound x) _))
  have four : 4*K ≤ b := by
    linarith only [scale,Nat.le_self_pow (by decide : 2 ≠ 0) K,Nat.mul_le_mul_right (K^2) ha,
      Nat.zero_le (a*K^2)]
  have a₁ := Nat.mul_le_mul_right d four
  have a₂ : b*d ≤ n := Nat.mul_div_le _ _
  change n ≤ K*Y.card at many
  linarith only [a₁,a₂,big,many,Nat.mul_le_mul_left K small,hn,four]

def Stars (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop) :=
  ∀ j a : ℕ, 0 < j → 0 < a → ∃ K N : ℕ, 0 < K ∧
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → ∀ t w,
      Minimum M t w → Fintype.card Q < j*(states M w).card →
      K*(Fintype.card Q+t) ≤ Fintype.card Q^2 → Stable M t K →
      Accessible M (Subtype.val : ↥(states M w) → Q) a t K

omit [Fintype Q] [Fintype X] in
theorem subcubic (conn : CernyRankClock.Connected F) (h : Stars F) : Subcubic F := by
  by_contra no
  obtain ⟨j,a,hj,ha,fail⟩ := obstruction conn no
  obtain ⟨K,N,hk,ok⟩ := h j a hj ha
  let b := 16*a*K^2
  have le : K ≤ b := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨c,_,result⟩ := fail b (hk.trans_le le)
  obtain ⟨α,Q,inst,eq,M,mem,hs,large,_,t,w,best,_,early,steady,rank,sparse⟩ := result N
  exact scarce ha hk (le_refl b) early sparse
    (ok M mem hs large t w best rank ((Nat.mul_le_mul_right _ le).trans early)
      (stable_mono steady le))

open CernyFixedReduction

omit [Fintype Q] [Fintype X] in
theorem general (h : Stars Strong.{u,v}) : Subcubic All.{u,v} :=
  reduction (subcubic (fun _ sc _ => sc) h)

end CernyStarCover
