module

public import Cerny.RankClock

/-!
# Selecting time intervals for arbitrarily many stages

Assume only that D(t) is monotone and takes values from 0 to n. Choose the final stage's time first.
Taking sufficiently many disjoint candidate intervals before it guarantees one where D increases
little. We perform this inductively on the number of stages.
-/

@[expose] public section

namespace CernyRankWindows

variable {n t i L s b p : ℕ} {D P : ℕ → ℕ}

/-- Selects the core at time t. Initially takes at least n+t, and at each stage fixes a tolerance
    1/P(a) independently of the next merge graph time n²/a. -/
def Layers (n : ℕ) (D P : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Prop
  | 0, l => n+t ≤ l
  | i+1, l => ∃ a u, Layers n D P t i u ∧ 0 < a ∧ 3*u+n^2/a ≤ l ∧
      P a*u ≤ n^2 ∧ P a*(D ((P a+2)*u)-D t) ≤ n

theorem Layers.lower (h : Layers n D P t i L) : n+t ≤ L := by
  induction i generalizing L with
  | zero => exact h
  | succ i ih =>
    obtain ⟨a,u,g,_,time,_⟩ := h
    exact (ih g).trans ((show u ≤ 3*u by omega).trans ((Nat.le_add_right _ _).trans time))

/-- The denominator s determines the upper endpoint and b determines the lower endpoint. For sufficiently large n,
    both endpoints are positive constant multiples of n². -/
def HasWindows (P : ℕ → ℕ) (i : ℕ) :=
  ∀ s : ℕ, 0 < s → ∃ b : ℕ, s ≤ b ∧ ∀ n : ℕ, b ≤ n →
    ∀ D : ℕ → ℕ, Monotone D → (∀ t, D t ≤ n) →
    ∃ t L, n^2/b ≤ t ∧ s*L ≤ n^2 ∧ Layers n D P t i L

/-- Tests m mutually disjoint candidates; if every candidate has a large increment,
    the total increment is bounded below. -/
theorem alternatives (h : HasWindows P i) (p m s : ℕ) (hs : 0 < s) :
    ∃ b : ℕ, s ≤ b ∧ ∀ n : ℕ, b ≤ n →
      ∀ D : ℕ → ℕ, Monotone D → (∀ t, D t ≤ n) →
      (∃ t L, n^2/b ≤ t ∧ s*L ≤ n^2 ∧ Layers n D P t i L ∧ p*(D ((p+2)*L)-D t) ≤ n) ∨
        p * D (n^2/b) + m*(n+1) ≤ p * D (n^2/s) := by
  induction m generalizing s with
  | zero => exact ⟨s,le_rfl,fun _ _ _ _ _ => Or.inr (by simp)⟩
  | succ m ih =>
    obtain ⟨u,su,first⟩ := h ((p+2)*s) (by positivity)
    have ss : 2*s ≤ (p+2)*s := Nat.mul_le_mul_right _ (by omega)
    have hu : 0 < u := by omega
    obtain ⟨b,ub,rest⟩ := ih u hu
    refine ⟨b,by omega,?_⟩
    intro n bn D mono bd
    obtain ⟨t,L,low,top,g⟩ := first n (by omega) D mono bd
    by_cases small : p*(D ((p+2)*L)-D t) ≤ n
    · exact Or.inl ⟨t,L,(Nat.div_le_div_left ub hu).trans low,
        (Nat.mul_le_mul_right L (by omega : s ≤ (p+2)*s)).trans top,g,small⟩
    rcases rest n bn D mono bd with ⟨t',L',lo,hi,G,H⟩ | large
    · exact Or.inl ⟨t',L',lo,(Nat.mul_le_mul_right L' (by omega : s ≤ u)).trans hi,G,H⟩
    right
    have inside : (p+2)*L ≤ n^2/s := (Nat.le_div_iff_mul_le hs).mpr (by linarith only [top])
    have jump : p*D t + (n+1) ≤ p*D ((p+2)*L) := by
      rw [Nat.mul_sub] at small
      omega
    rw [Nat.succ_mul]
    have l := Nat.mul_le_mul_left p (mono low)
    have r := Nat.mul_le_mul_left p (mono inside)
    omega

theorem exists_small (h : HasWindows P i) (p s : ℕ) (hs : 0 < s) :
    ∃ b : ℕ, s ≤ b ∧ ∀ n : ℕ, b ≤ n →
      ∀ D : ℕ → ℕ, Monotone D → (∀ t, D t ≤ n) →
      ∃ t L, n^2/b ≤ t ∧ s*L ≤ n^2 ∧ Layers n D P t i L ∧ p*(D ((p+2)*L)-D t) ≤ n := by
  obtain ⟨b,sb,alt⟩ := alternatives h p (p+1) s hs
  refine ⟨b,sb,?_⟩
  intro n bn D mono bd
  rcases alt n bn D mono bd with ok | impossible
  · exact ok
  have upper := Nat.mul_le_mul_left p (bd (n^2/s))
  linarith only [upper,impossible,Nat.zero_le (p*D (n^2/b)),Nat.zero_le n,Nat.zero_le p]

/-- The tolerance can be chosen freely for each a, with no restriction on how fast P grows. -/
theorem windows (P : ℕ → ℕ) (i : ℕ) : HasWindows P i := by
  induction i with
  | zero =>
    intro s hs
    refine ⟨2*s,by omega,?_⟩
    intro n sn D _ _
    refine ⟨n^2/(2*s),n+n^2/(2*s),le_rfl,?_,by rw [Layers]⟩
    linarith only [Nat.mul_le_mul_right n sn, Nat.mul_div_le (n^2) (2*s)]
  | succ i ih =>
    intro s hs
    obtain ⟨b,sb,all⟩ := exists_small ih (P (2*s)) (6*s+P (2*s)) (by omega)
    refine ⟨b,by omega,?_⟩
    intro n bn D mono bd
    obtain ⟨t,L,low,top,g,small⟩ := all n bn D mono bd
    refine ⟨t,3*L+n^2/(2*s),low,?_,?_⟩
    · linarith only [top,Nat.zero_le (P (2*s)*L),Nat.mul_div_le (n^2) (2*s)]
    · exact ⟨2*s,L,g,by omega,le_rfl,
        (Nat.mul_le_mul_right L (Nat.le_add_left _ _)).trans top,small⟩

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyWeightedGrowth CernyFixedDepth
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] {X : Type*}
  [Fintype X] [DecidableEq X] {M : DFA α Q} {ι : X → Q} {π : Q → X}
  {w : List α} {B : ℕ → ℕ} {j k T : ℕ}

/-- Tracks the change in rank from time t up to a time allowing repeated transport. -/
def Stable (M : DFA α Q) (t b : ℕ) :=
  b * (CernyRankClock.deficit M ((b+2)*(Fintype.card Q+t)) - CernyRankClock.deficit M t) ≤
    Fintype.card Q

/-- Requires maximum degree at least n/B(a) at time n²/a.
    This is needed only when the core can be constructed cheaply and the subsequent rank stays stable for a while. -/
def Dense (M : DFA α Q) (ι : X → Q) (t : ℕ) (B : ℕ → ℕ) :=
  ∀ a : ℕ, 0 < a → B a * (Fintype.card Q + t) ≤ Fintype.card Q^2 → Stable M t (B a) →
    ∃ x, Fintype.card Q ≤ B a * (graph M ι (Fintype.card Q^2/a) x).card

def scale (j : ℕ) (B : ℕ → ℕ) (a : ℕ) := 2048*j^3*B a

def weight (j : ℕ) : ℚ := 1/(2*(j:ℚ))

theorem rank_loss (core : Core M ι π w) (best : Minimum M t w)
    (long : Fintype.card Q+t ≤ L) (f : X → X) (hf : Returns M ι L f) :
    loss f ≤ CernyRankClock.deficit M (2*L) - CernyRankClock.deficit M t := by
  obtain ⟨u,hu,act⟩ := hf
  have lift : (states M (w++u)).card ≤ (univ.image f).card :=
    rank_lift M ι w π core.factor u f (fun x => (act x).symm)
  have big := CernyRankClock.deficit_spec (M := M) (t := 2*L) (w++u)
    (by rw [List.length_append]; have := best.short; omega)
  have low := best.low _ (minimum M t).choose_spec.short
  have early : CernyRankClock.deficit M t ≤ Fintype.card Q - Fintype.card X := by
    rw [core.card]
    exact Nat.sub_le_sub_left low _
  have eq := core.card
  have le := card_le_univ (states M w)
  unfold loss
  omega

omit [DecidableEq Q] in
theorem transfer (core : Core M ι π w) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (long : Fintype.card Q + w.length ≤ L)
    (few : ∀ f, Returns M ι L f → p * loss f ≤ Fintype.card Q) (pb : 2*b ≤ p)
    (hb : 0 < b) {H : ℕ} (high : ∃ z, Fintype.card Q ≤ b*(graph M ι H z).card) (x : X) :
    (Fintype.card Q:ℚ)/(2*b) ≤ (graph M ι (H+L) x).card := by
  obtain ⟨z,hz⟩ := high
  obtain ⟨⟨u,hu⟩,hit⟩ := one_step M ι π core.onto sc x z
  let f (y : X) := π (M.evalFrom (ι y) u)
  have fx : f x = z := hit
  have map (y : X) : ι (f y) = M.evalFrom (ι y) (u++w) := by
    rw [DFA.evalFrom_of_append]
    exact core.factor _
  have len : (u++w).length ≤ L := by rw [List.length_append]; omega
  have deg := degree (M := M) (ι := ι) (t := H) (u := H+L)
    (D := loss f) (f := f) (u++w) (by omega) map (by unfold loss; omega) x
  rw [fx] at deg
  have e := (Nat.mul_le_mul_right _ pb).trans (few f ⟨_,len,fun i => (map i).symm⟩)
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2*b)).mpr
  suffices Fintype.card Q ≤ (graph M ι (H+L) x).card * (2*b) by exact_mod_cast this
  linarith only [hz,e,Nat.mul_le_mul_left b deg]

private theorem error_bound {m e : ℕ} (hn : 0 < n) (hj : 0 < j) (hb : 0 < b)
    (hm : m ≤ n) (ht : n^2 ≤ 8*j*T)
    (loss : (2048*j^3*b)*e ≤ n) (fee : (2048*j^3*b)*L ≤ n^2) :
    2*(T:ℚ)*e + 16*(m:ℚ)*L < T*(weight j^2*((n:ℚ)/(2*b))) := by
  have jit : (1:ℚ) ≤ j := by exact_mod_cast hj
  have pos : (0:ℚ) < T := by
    have h : 0 < T := Nat.pos_of_ne_zero fun eq => by
      rw [eq,mul_zero] at ht
      exact (show 0 < n^2 by positivity).not_ge ht
    exact_mod_cast h
  have cheap : (2048:ℚ)*j^3*b*L ≤ 8*j*T := by exact_mod_cast fee.trans ht
  have eb : (2048:ℚ)*j^3*b*e ≤ n := by exact_mod_cast loss
  have mb : (m:ℚ) ≤ n := by exact_mod_cast hm
  have hp : (0:ℚ) < 2048*j^3*b := by positivity
  apply lt_of_mul_lt_mul_left _ hp.le
  have eq : 2048*(j:ℚ)^3*b*(T*(weight j^2*((n:ℚ)/(2*b)))) = 256*j*T*n := by
    unfold weight
    field_simp
    ring
  rw [eq]
  linarith only [
    mul_le_mul_of_nonneg_left eb pos.le,
    mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg (α := ℚ) m),
    mul_le_mul_of_nonneg_left mb (show (0:ℚ) ≤ j*(T:ℚ) by positivity),
    mul_le_mul_of_nonneg_right jit (show (0:ℚ) ≤ T*(n:ℚ) by positivity),
    show (0:ℚ) < T*(n:ℚ) by positivity]

theorem Layers.sequence (h : Layers n D P t k L) :
    ∃ l a : ℕ → ℕ, l k = L ∧ (∀ i ≤ k, n+t ≤ l i ∧ l i ≤ L) ∧
      ∀ i < k, 0 < a i ∧ 3*l i+n^2/a i ≤ l (i+1) ∧
        P (a i)*l i ≤ n^2 ∧ P (a i)*(D ((P (a i)+2)*l i)-D t) ≤ n := by
  induction k generalizing L with
  | zero =>
    exact ⟨fun _ => L,fun _ => 0,rfl,fun _ _ => ⟨h,le_rfl⟩,fun _ hi => by omega⟩
  | succ k ih =>
    have endpt := h.lower
    obtain ⟨a,u,prior,ap,lt,fee,loss⟩ := h
    obtain ⟨f,g,last,range,steps⟩ := ih prior
    have le : u ≤ L := (show u ≤ 3*u by omega).trans ((Nat.le_add_right _ _).trans lt)
    refine ⟨fun i => if i ≤ k then f i else L,fun i => if i < k then g i else a,
      by simp,?_,?_⟩
    · intro i hi
      dsimp only
      split
      next pre => exact ⟨(range i pre).1,(range i pre).2.trans le⟩
      next => exact ⟨endpt,le_rfl⟩
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with pre | rfl
      · simpa only [pre,pre.le,show i+1 ≤ k from pre,↓reduceIte] using steps i pre
      · simpa [last] using And.intro ap (And.intro lt (And.intro fee loss))

theorem to_schedule (core : Core M ι π w) (best : Minimum M t w)
    (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (dense : Dense M ι t B) (hB : ∀ a, 0 < B a) (hj : 0 < j)
    (layers : Layers (Fintype.card Q) (CernyRankClock.deficit M) (scale j B) t (2*j+1) L)
    (low : Fintype.card Q^2 ≤ 8*j*T) (room : 2*L ≤ T) :
    ∃ l H d, Schedule M ι w T (weight j) (2*j+1) l H d := by
  let n := Fintype.card Q
  have hn : 0 < n := CernyRankClock.card_pos M
  have hm : Fintype.card X ≤ n := core.card.le.trans (card_le_univ _)
  have tp : 0 < T := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at low
    exact (show 0 < n^2 by positivity).not_ge low
  obtain ⟨l,a,_,rng,st⟩ := layers.sequence
  have len (i) (hi : i ≤ 2*j+1) : n+w.length ≤ l i :=
    (Nat.add_le_add_left best.short _).trans (rng i hi).1
  have few (i) (hi : i < 2*j+1) (f : X → X) (hf : Returns M ι (l i) f) :
      scale j B (a i) * loss f ≤ n :=
    (Nat.mul_le_mul_left _ ((rank_loss core best (rng i hi.le).1 _ hf).trans
      (Nat.sub_le_sub_right (CernyRankClock.deficit_mono M (Nat.mul_le_mul_right (l i)
        (by omega : 2 ≤ scale j B (a i)+2))) _))).trans (st i hi).2.2.2
  refine ⟨l,fun i => n^2/a i+l i,fun i => (n:ℚ)/(2*B (a i)),
    tp,by unfold weight; positivity,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold weight
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  · intro i hi
    have bound := (rng i hi).2
    omega
  · intro i hi
    have pr := len i hi.le
    have co := (st i hi).2.1
    change l i+(n^2/a i+l i)+n+w.length ≤ l (i+1)
    change 3*l i+n^2/a i ≤ l (i+1) at co
    omega
  · intro i hi
    exact hn.trans_le ((Nat.le_add_right _ _).trans (len i hi.le))
  · intros; positivity
  · intro i hi x
    have lower : 2*B (a i) ≤ scale j B (a i) :=
      Nat.mul_le_mul_right _ (by have := Nat.pow_pos hj (n := 3); omega)
    have short : B (a i)*(n+t) ≤ n^2 :=
      (Nat.mul_le_mul (show B (a i) ≤ scale j B (a i) by omega) (rng i hi.le).1).trans
        (st i hi).2.2.1
    have lowB : B (a i) ≤ scale j B (a i) := by omega
    have stable : Stable M t (B (a i)) :=
      (Nat.mul_le_mul lowB (Nat.sub_le_sub_right (CernyRankClock.deficit_mono M
        (Nat.mul_le_mul (Nat.add_le_add_right lowB 2) (rng i hi.le).1)) _)).trans (st i hi).2.2.2
    exact transfer core sc (len i hi.le) (few i hi) lower (hB _) (dense _ (st i hi).1 short stable) x
  · intro i hi f hf
    exact error_bound hn hj (hB _) hm low (few i hi _ hf) (st i hi).2.2.1

/-- Either the target fraction is reached, or there is a minimum-rank word whose degree is sufficiently large at all tested times. -/
def Usable (M : DFA α Q) (j t : ℕ) (B : ℕ → ℕ) : Prop :=
  ∃ w : List α, Minimum M t w ∧
    (j * (states M w).card ≤ Fintype.card Q ∨
      Dense M (Subtype.val : ↥(states M w) → Q) t B)

private theorem target (hj : 0 < j) (big : 8*j ≤ n) :
    n^2 ≤ 8*j*(n^2/(4*j)) := by
  have sq : 8*j ≤ n^2 := big.trans (Nat.le_self_pow (by decide) n)
  have high := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*j)).mp (Nat.lt_succ_self (n^2/(4*j)))
  rw [Nat.succ_mul] at high
  linarith only [high,sq]

theorem extend (hj : 0 < j) (hB : ∀ a, 0 < B a)
    (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (layers : Layers (Fintype.card Q) (CernyRankClock.deficit M) (scale j B) t (2*j+1) L)
    (room : 8*j*L ≤ Fintype.card Q^2) (useful : Usable M j t B)
    (w₀ : List α) (big : Fintype.card Q < j * rest M w₀) :
    Progress M (2*j) (Fintype.card Q^2) w₀ := by
  obtain ⟨w,best,good⟩ := useful
  let n := Fintype.card Q
  let T := n^2 / (4*j)
  have hn : 0 < n := CernyRankClock.card_pos M
  have hn' : 8*j ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have h := (Nat.mul_le_mul_left (8*j) layers.lower).trans room
    change 8*j*(n+t) ≤ n^2 at h
    linarith only [h,Nat.zero_le (j*t)]
  have long : w.length ≤ L := best.short.trans ((Nat.le_add_left _ _).trans layers.lower)
  have time : 2*L ≤ T := (Nat.le_div_iff_mul_le (by omega : 0 < 4*j)).mpr (by
    change 8*j*L ≤ n^2 at room
    linarith only [room])
  have price : 2*j*(w.length+T) ≤ n^2 := by
    linarith only [show 4*j*T ≤ n^2 from Nat.mul_div_le _ _,
      Nat.mul_le_mul_left j (long.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans time))]
  rcases good with small | dense
  · have lt : rest M w < rest M w₀ := by
      have strict : (states M w).card < rest M w₀ :=
        Nat.lt_of_mul_lt_mul_left (small.trans_lt big)
      unfold rest at *
      omega
    have reserve := Nat.mul_le_mul_left (n^2) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at reserve
    apply progress_of_word w lt
    have cheap : 2*j*w.length ≤ n^2 :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans price
    change _ + n^2*_ ≤ n^2*_
    omega
  · let X := ↥(states M w)
    have core := of_image M w
    obtain ⟨l,H,d,s⟩ := to_schedule core best sc dense hB hj layers (target hj hn') time
    apply progress core sc s price
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℚ) by positivity)
    have count : Fintype.card X ≤ (states M w₀).card*j := by
      rw [mul_comm]
      exact (core.card.le.trans (card_le_univ _)).trans
        (big.le.trans (Nat.mul_le_mul_left j (Nat.sub_le _ _)))
    refine le_trans ?_ (show (Fintype.card X:ℚ) ≤ (states M w₀).card*(j:ℚ) by exact_mod_cast count)
    change 2*weight j*Fintype.card X*j ≤ (Fintype.card X:ℚ)
    unfold weight
    field_simp
    linarith

/-- Finitary criterion: without assuming anything about how the rank drops, it suffices that for each
    fixed j there is a time t where some minimum-rank word satisfies the condition. -/
theorem test (hj : 0 < j) (hB : ∀ a, 0 < B a) :
    ∃ b, 8*j ≤ b ∧ ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
      (M : DFA α Q), b ≤ Fintype.card Q → (∀ x y, ∃ u, M.evalFrom x u = y) →
      ∃ t, Fintype.card Q^2/b ≤ t ∧ 8*j*(Fintype.card Q+t) ≤ Fintype.card Q^2 ∧
        (Usable M j t B → ∀ w, Fintype.card Q < j*rest M w →
          Progress M (2*j) (Fintype.card Q^2) w) := by
  obtain ⟨b,hb,get⟩ := windows (scale j B) (2*j+1) (8*j) (by omega)
  refine ⟨b,hb,?_⟩
  intro α Q _ _ M large sc
  obtain ⟨t,L,low,room,layers⟩ := get _ large _ (CernyRankClock.deficit_mono M)
    (fun _ => Nat.sub_le _ _)
  exact ⟨t,low,(Nat.mul_le_mul_left (8*j) layers.lower).trans room,
    extend hj hB sc layers room⟩

/-- Unless every minimum-rank word in the specified time interval fails, we obtain the leading coefficient 1/j. -/
theorem alternative (hj : 0 < j) (hB : ∀ a, 0 < B a) :
    ∃ b, 8*j ≤ b ∧ ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
      (M : DFA α Q), b ≤ Fintype.card Q → Sync M → (∀ x y, ∃ u, M.evalFrom x u = y) →
      (∃ w : List α, j*w.length ≤ Fintype.card Q^3 ∧ ∃ z, ∀ x, M.evalFrom x w = z) ∨
      ∃ t, Fintype.card Q^2/b ≤ t ∧ 8*j*(Fintype.card Q+t) ≤ Fintype.card Q^2 ∧
        ∀ w, Minimum M t w → Fintype.card Q < j*(states M w).card ∧
          ∃ a, 0 < a ∧ B a*(Fintype.card Q+t) ≤ Fintype.card Q^2 ∧
            Stable M t (B a) ∧ ∀ x, B a*(graph M (Subtype.val : ↥(states M w) → Q) (Fintype.card Q^2/a) x).card <
              Fintype.card Q := by
  obtain ⟨b,hb,get⟩ := test.{u,v} hj hB
  refine ⟨b,hb,?_⟩
  intro α Q _ _ M large hs sc
  obtain ⟨t,lo,hi,prog⟩ := get M large sc
  by_cases ok : Usable M j t B
  · left
    simpa using fixed_bound hs j 0 hj (by
      dsimp only
      simp only [mul_zero,zero_mul,add_zero]
      exact fun w _ => prog ok w)
  · right
    refine ⟨t,lo,hi,?_⟩
    intro w best
    have h : ¬ Dense M (Subtype.val : ↥(states M w) → Q) t B :=
      fun j => ok ⟨w,best,Or.inr j⟩
    unfold Dense at h
    push Not at h
    exact ⟨lt_of_not_ge fun low => ok ⟨w,best,Or.inl low⟩, h⟩

variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

/-- Simultaneously guarantees the required degrees at multiple times on a single core.
    The lower-bound denominator B may depend on both j and the time denominator a. -/
def EarlyPairs : Prop :=
  ∀ j : ℕ, 0 < j → ∃ B : ℕ → ℕ, (∀ a, 0 < B a) ∧ ∃ N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        ∀ t, 8*j*(Fintype.card Q+t) ≤ Fintype.card Q^2 → Usable M j t B

variable {F}

omit [Fintype Q] [DecidableEq Q] in
theorem subcubic (conn : CernyRankClock.Connected F) (h : EarlyPairs F) : Subcubic F := by
  apply small_iff.mp
  intro j hj
  obtain ⟨B,hB,N,use⟩ := h j hj
  obtain ⟨b,_,get⟩ := test.{u,v} hj hB
  refine ⟨0,max N b,?_⟩
  intro α Q _ _ M mem hs large w _ big
  obtain ⟨n₁,n₂⟩ := max_le_iff.mp large
  obtain ⟨t,_,hi,ok⟩ := get M n₂ (conn M mem hs)
  simpa using ok (use M mem hs n₁ t hi) w big

end CernyRankWindows
