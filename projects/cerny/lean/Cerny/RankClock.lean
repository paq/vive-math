module

public import Cerny.WeightedGrowth

/-!
# Iterated time scales from ranks of short words

Using the full state set, the suffix of a shortest merging word alone yields a
lower bound on the maximum degree. Measuring time in linear units of n, each
stage updates u to a constant multiple of u + D(nu), where D(t) is the maximum
rank drop in t steps. A uniform bound at fixed depth gives a sufficient
condition for subcubic reset thresholds.
-/

@[expose] public section

namespace CernyRankClock

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open CernyWeightedGrowth CernyFixedDepth
open scoped Classical

universe u v

variable {α : Type u} {Q : Type v} [Fintype Q] {M : DFA α Q} {n j T u₀ a : ℕ}

theorem card_pos (M : DFA α Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨M.start⟩

/-- A shortest merging word of length t yields t distinct edges to count. -/
private theorem many {x y : Q} (P : ShortestPath M T x y) :
    T ≤ ∑ p : Q, (graph M id T p).card := by
  classical
  let E := (univ : Finset Q).sigma (graph M id T)
  let e : Fin T → Σ _ : Q, Q := fun i => ⟨P.left i,P.right i⟩
  have inj : Function.Injective e := by
    intro i j h
    apply P.unique
    exact congrArg (fun a : Σ _ : Q, Q => ({a.1,a.2} : Finset Q)) h
  have sub : univ.image e ⊆ E := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨mem_univ _,mem_graph.mpr
      ⟨(P.distinct i).symm,(P.merge_at i).mono (Nat.sub_le _ _)⟩⟩
  simpa only [E,card_image_of_injective _ inj,card_univ,Fintype.card_fin,card_sigma]
    using card_le_card sub

/-- Leave a small margin and count only one orientation. -/
theorem max_degree (hs : Sync M) (ha : a < Fintype.card Q) :
    ∃ z : Q, a ≤ (graph M id (Fintype.card Q*a) z).card := by
  classical
  let t := Fintype.card Q*a
  by_cases all : ∀ p q : Q, Merges M t p q
  · have eq : graph M id t M.start = univ.erase M.start := by
      ext q
      simp only [mem_graph,mem_erase,mem_univ,and_true,id_eq,all]
    refine ⟨M.start,?_⟩
    change a ≤ (graph M id t M.start).card
    rw [eq,card_erase_of_mem (mem_univ _),card_univ]
    omega
  push Not at all
  obtain ⟨x,y,bad⟩ := all
  have ex : ∃ r, Merges M r x y := ⟨_,pair_bound M hs x y⟩
  let r := Nat.find ex
  have hit := Nat.find_spec ex
  have long : t < r := lt_of_not_ge fun h => bad (hit.mono h)
  obtain ⟨P⟩ := shortestPath_exists hit (Nat.find_min ex (by change r-1 < r; omega))
  by_cases ht : t = 0
  · exact ⟨M.start,by
      have h : a = 0 := (Nat.mul_eq_zero.mp ht).resolve_left (card_pos M).ne'
      simp [h]⟩
  let i : Fin r := ⟨r-t,by omega⟩
  have len : r-i.val = t := by unfold i; simp only; omega
  have short := P.merge_at i
  have min := P.minimal_at i
  rw [len] at short min
  obtain ⟨W⟩ := shortestPath_exists short min
  by_contra! low
  have high : ∑ p : Q, (graph M id t p).card < ∑ _p : Q, a := by
    exact sum_lt_sum (fun p _ => (low p).le) ⟨M.start,mem_univ _,low M.start⟩
  rw [sum_const,card_univ,smul_eq_mul] at high
  exact high.not_ge (many W)

variable [DecidableEq Q]

/-- Maximum defect achieved on the full state set by a word of length at most t. -/
noncomputable def deficit (M : DFA α Q) (t : ℕ) :=
  Fintype.card Q - (states M (minimum M t).choose).card

theorem deficit_spec {t : ℕ} (w : List α) (hw : w.length ≤ t) :
    Fintype.card Q ≤ (states M w).card + deficit M t := by
  have h := (minimum M t).choose_spec.low w hw
  unfold deficit
  omega

theorem deficit_mono (M : DFA α Q) : Monotone (deficit M) := by
  intro s t le
  exact Nat.sub_le_sub_left ((minimum M t).choose_spec.low _
    ((minimum M s).choose_spec.short.trans le)) _

/-- Use transport via strong connectivity only once. -/
theorem min_degree (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (ha : a < Fintype.card Q) (x : Q) :
    a ≤ (graph M id (Fintype.card Q*a+Fintype.card Q) x).card + deficit M (Fintype.card Q) := by
  obtain ⟨z,hz⟩ := max_degree hs ha
  obtain ⟨w,hw⟩ := sc x z
  obtain ⟨b,hb,hit⟩ := short_detect M {x} id
    (fun t => if t = z then 1 else 0) ⟨w,by simp [hw]⟩
  have reach : M.evalFrom x b = z := by simpa using hit
  have h := degree (M := M) (ι := id) (f := fun q => M.evalFrom q b)
    (t := Fintype.card Q*a) (u := Fintype.card Q*a+Fintype.card Q)
    b (by omega) (fun _ => rfl) (deficit_spec b hb.le) x
  simp only [reach] at h
  exact hz.trans h

/-- Stage times measured in units of n steps. -/
noncomputable def ticks (M : DFA α Q) (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (512*j^3 + 4) * (ticks M j i + deficit M (Fintype.card Q * ticks M j i))

theorem ticks_mono (M : DFA α Q) (j : ℕ) : Monotone (ticks M j) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [ticks]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem ticks_pos (M : DFA α Q) (j i : ℕ) : 0 < ticks M j i :=
  (show 0 < ticks M j 0 by rw [ticks]; decide).trans_le (ticks_mono M j (Nat.zero_le _))

private theorem stability {b e : ℕ} (hj : 0 < j) (hn : 0 < n) (ht : n^2 ≤ 4*j*T)
    (hu : 0 < u₀) (hl : u₀ ≤ b) (he : e ≤ b) :
    2*(T:ℚ)*e + 16*(n:ℚ)*(↑(n*u₀) : ℚ) <
      T*((1/(2*(j:ℚ)))^2*((512*j^3*b : ℕ):ℚ)) := by
  have jp : (1:ℚ) ≤ j := by exact_mod_cast hj
  have np : (0:ℚ) < n := by exact_mod_cast hn
  have nn : (n:ℚ)^2 ≤ 4*j*T := by exact_mod_cast ht
  have up : (0:ℚ) < u₀ := by exact_mod_cast hu
  have ub : (u₀:ℚ) ≤ b := by exact_mod_cast hl
  have eb : (e:ℚ) ≤ b := by exact_mod_cast he
  have bp := up.trans_le ub
  have tp : (0:ℚ) < T := by
    have ht' : 0 < T := Nat.pos_of_ne_zero fun z => by
      rw [z,mul_zero] at ht
      exact (show 0 < n^2 by positivity).not_ge ht
    exact_mod_cast ht'
  have j0 : 0 < (j:ℚ) := by positivity
  push_cast
  have eq : (1/(2*(j:ℚ)))^2*(512*(j:ℚ)^3*b) = 128*(j:ℚ)*b := by
    field_simp
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left eb tp.le, mul_le_mul_of_nonneg_right nn up.le,
    mul_le_mul_of_nonneg_left ub (show (0:ℚ) ≤ j*(T:ℚ) by positivity),
    mul_le_mul_of_nonneg_right jp (show (0:ℚ) ≤ T*(b:ℚ) by positivity),
    show (0:ℚ) < T*(b:ℚ) by positivity]

private theorem time_bound (hn : 4*j ≤ n) (hj : 0 < j) :
    n^2 ≤ 4*j*(n^2/(2*j)) := by
  have sq : 4*j ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  have p : 0 < 2*j := by omega
  have high := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (n^2/(2*j)))
  rw [Nat.succ_mul] at high
  linarith only [high,sq]

/-- If the final time fits within the bound, we obtain a schedule with the full state set as the core. -/
theorem schedule (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hj : 0 < j) (fits : 4*j*ticks M j (2*j+1) ≤ Fintype.card Q) :
    ∃ L H d, Schedule M id [] (Fintype.card Q^2 / (2*j))
      (1/(2*j)) (2*j+1) L H d := by
  let n := Fintype.card Q
  let T := n^2/(2*j)
  let a := ticks M j
  let b i := a i + deficit M (n * a i)
  let K := 512*j^3
  have hn : 0 < n := card_pos M
  have large : 4*j ≤ n := (Nat.le_mul_of_pos_right _ (ticks_pos M j _)).trans fits
  have lower : n^2 ≤ 4*j*T := time_bound large hj
  have tp : 0 < T := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at lower
    exact (show 0 < n^2 by positivity).not_ge lower
  have step (i : ℕ) : a (i+1) = (K+4)*b i := by simp only [a,b,K,n,ticks]
  have small (i) (hi : i ≤ 2*j+1) : 4*j*a i ≤ n :=
    (Nat.mul_le_mul_left _ (ticks_mono M j hi)).trans fits
  have ap (i) : 0 < a i := ticks_pos M j i
  have bp (i) : 0 < b i := (ap i).trans_le (Nat.le_add_right _ _)
  refine ⟨fun i => n*a i,fun i => n*((K+1)*b i)+n,fun i => ↑(K*b i),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact tp
  · positivity
  · rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  · intro i hi
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*j)).mpr
    change 2 * (n*a i) * (2*j) ≤ n^2
    linarith only [Nat.mul_le_mul_left n (small i hi)]
  · intro i _
    change n*a i + (n*((K+1)*b i)+n) + n + 0 ≤ n*a (i+1)
    rw [step]
    have h : a i+2 ≤ 3*b i := by
      have u := ap i
      unfold b
      omega
    linarith only [Nat.mul_le_mul_left n h]
  · intro i _
    exact Nat.mul_pos hn (ap _)
  · intros; positivity
  · intro i hi x
    have pair : (K+1)*b i < Fintype.card Q := calc
      _ < (K+4)*b i := Nat.mul_lt_mul_of_pos_right (by omega) (bp _)
      _ = a (i+1) := (step i).symm
      _ ≤ 4*j*a (i+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ n := small (i+1) hi
    have md := min_degree hs sc pair x
    have de : deficit M n ≤ b i :=
      (deficit_mono M (Nat.le_mul_of_pos_right n (ap i))).trans (Nat.le_add_left _ _)
    change (K+1)*b i ≤ (graph M id (n*((K+1)*b i)+n) x).card + deficit M n at md
    have bn : (K+1)*b i = K*b i + b i := Nat.succ_mul _ _
    exact Nat.cast_le.mpr (by omega)
  · intro i _ f hf
    apply stability hj hn lower (ap i) (Nat.le_add_right _ _)
    obtain ⟨w,hw,act⟩ := hf
    have eq : f = fun q => M.evalFrom q w := funext fun q => (act q).symm
    rw [eq]
    exact (show loss (fun q => M.evalFrom q w) ≤ deficit M (n*a i) from
      Nat.sub_le_iff_le_add'.mpr (deficit_spec w hw)).trans (Nat.le_add_left _ _)

omit [Fintype Q] [DecidableEq Q] in
theorem whole (M : DFA α Q) : Core M id id [] :=
  ⟨Function.injective_id,Function.surjective_id,fun _ => rfl⟩

private theorem ratio (n j : ℕ) (hj : 0 < j) :
    2*(1/(2*(j:ℚ)))*n*j ≤ n := by
  have jp : 0 < (j:ℚ) := by positivity
  field_simp
  linarith

/-- Reset word length derived purely from a finite numerical condition. -/
theorem reset (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hj : 0 < j) (fits : 4*j*ticks M j (2*j+1) ≤ Fintype.card Q) :
    ∃ w : List α, j*w.length ≤ (Fintype.card Q)^3 ∧ ∃ z, ∀ x, M.evalFrom x w = z := by
  obtain ⟨L,H,d,s⟩ := schedule hs sc hj fits
  have cost : 2*j*(([] : List α).length+Fintype.card Q^2/(2*j)) ≤
      Fintype.card Q^2 + 2*j*0*Fintype.card Q := by
    simpa using Nat.mul_div_le (Fintype.card Q^2) (2*j)
  simpa using fixed (whole M) sc s hs hj (ratio _ j hj) cost

/-- Under the same condition, any given starting set can be compressed by at least one state. -/
theorem compress (hs : Sync M) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hj : 0 < j) (fits : 4*j*ticks M j (2*j+1) ≤ Fintype.card Q)
    (S : Finset Q) (big : Fintype.card Q ≤ j*S.card) :
    ∃ w : List α, 2*j*w.length ≤ (Fintype.card Q)^2 ∧ (run M S w).card < S.card := by
  obtain ⟨L,H,d,s⟩ := schedule hs sc hj fits
  have enough : 2*(1/(2*(j:ℚ)))*Fintype.card Q ≤ S.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℚ) by positivity)
    refine (ratio _ j hj).trans ?_
    rw [mul_comm (S.card:ℚ)]
    exact_mod_cast big
  obtain ⟨w,len,lt⟩ := drop_set (whole M) sc s S enough
  simp only [List.length_nil,zero_add] at len
  exact ⟨w,(Nat.mul_le_mul_left _ len).trans (Nat.mul_div_le _ _),lt⟩

variable (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop)

/-- As length divided by n² tends to 0, the rank drop divided by n tends uniformly to 0. -/
def ContinuousAtZero : Prop :=
  ∀ p : ℕ, 0 < p → ∃ c N : ℕ, 0 < c ∧
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
      ∀ t, c*t ≤ Fintype.card Q^2 → p*deficit M t ≤ Fintype.card Q

def Connected : Prop :=
  ∀ {α : Type u} {Q : Type v} [Fintype Q] (M : DFA α Q), F α Q M → Sync M →
    ∀ x y, ∃ w, M.evalFrom x w = y

variable {F}

omit [Fintype Q] [DecidableEq Q] in
theorem ticks_small (h : ContinuousAtZero F) (j i p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → p * ticks M j i ≤ Fintype.card Q := by
  induction i generalizing p with
  | zero =>
    exact ⟨p,fun _ _ _ large => by rwa [ticks,mul_one]⟩
  | succ i ih =>
    let a := p*(512*j^3+4)
    have ap : 0 < 2*a := by unfold a; positivity
    obtain ⟨c,N,_,bound⟩ := h (2*a) ap
    obtain ⟨N',step⟩ := ih (2*a+c) (by omega)
    refine ⟨max N N',?_⟩
    intro α Q _ _ M mem hs big
    obtain ⟨bn,bn'⟩ := max_le_iff.mp big
    have sm := step M mem hs bn'
    rw [add_mul] at sm
    have loss := bound M mem hs bn (Fintype.card Q * ticks M j i) (by
      linarith only [Nat.mul_le_mul_left (Fintype.card Q)
        (show c*ticks M j i ≤ Fintype.card Q by omega)])
    rw [ticks,← mul_assoc]
    change a*(_+_) ≤ _
    linarith only [sm,loss,Nat.zero_le (c*ticks M j i)]

omit [Fintype Q] [DecidableEq Q] in
/-- For a family with short-time continuity of rank, fixed depth implies an o(n³) bound. -/
theorem subcubic (conn : Connected F) (h : ContinuousAtZero F) : Subcubic F := by
  apply small_iff.mp
  intro j hj
  obtain ⟨N,bound⟩ := ticks_small h j (2*j+1) (4*j) (by omega)
  refine ⟨0,N,?_⟩
  intro α Q _ _ M mem hs large w _ big
  obtain ⟨L,H,d,s⟩ := schedule hs (conn M mem hs) hj (bound M mem hs large)
  have cost : 2*j*(([] : List α).length+Fintype.card Q^2/(2*j)) ≤
      Fintype.card Q^2 + 2*j*0*Fintype.card Q := by
    simpa using Nat.mul_div_le (Fintype.card Q^2) (2*j)
  apply progress (whole M) (conn M mem hs) s cost
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℚ) by positivity)
  refine (ratio _ j hj).trans ?_
  rw [mul_comm ((states M w).card:ℚ)]
  exact_mod_cast (big.le.trans (Nat.mul_le_mul_left j (Nat.sub_le (states M w).card 1)))

end CernyRankClock
