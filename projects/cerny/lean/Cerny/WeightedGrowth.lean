module

public import Cerny.FixedDepth

/-!
# Expanding Weighted Cliques

Suppose a set cannot be compressed by short words. Starting from its indicator function,
repeatedly push weights forward onto the image and average while preserving the invariant
that any short merge collects total weight at most 1. Choosing weights with small sum of
squares ensures small weight change under words with small rank loss, enabling multi-step merging.
-/

@[expose] public section

namespace CernyWeightedGrowth

open Finset CernyRanks CernyReturn CernyThreshold CernyTransport
open scoped Classical

variable {X Q α : Type*} [Fintype X] [DecidableEq X]

/-- Pushforward of the weight function along a map f. -/
def push (f : X → X) (y : X → ℚ) (z : X) : ℚ :=
  ∑ p ∈ univ with f p = z, y p

def energy (y : X → ℚ) := ∑ p, (y p)^2

def loss (f : X → X) := Fintype.card X - (univ.image f).card

variable {y z : X → ℚ} {f g : X → X}

theorem total (f : X → X) (y : X → ℚ) : ∑ x, push f y x = ∑ x, y x :=
  sum_fiberwise _ _ _

theorem push_nonneg (hy : ∀ x, 0 ≤ y x) (f : X → X) (x : X) : 0 ≤ push f y x :=
  sum_nonneg fun i _ => hy i

@[simp] theorem push_id (y : X → ℚ) (x : X) : push id y x = y x := by
  simp [push, sum_filter]

theorem chain (f g : X → X) (y : X → ℚ) : push g (push f y) = push (g ∘ f) y := by
  funext z
  unfold push
  rw [sum_filter, sum_filter, ← sum_fiberwise univ f (fun i => if (g ∘ f) i = z then y i else 0)]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : g a = z
  · simp only [h, ↓reduceIte]
    exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2, h]
  simp only [h, ↓reduceIte]
  symm
  apply sum_eq_zero
  intro p _
  rename_i hp
  simp [(mem_filter.mp hp).2, h]

def avg (y z : X → ℚ) (p : X) := (y p + z p)/2

theorem push_avg (f : X → X) (y z : X → ℚ) : push f (avg y z) = avg (push f y) (push f z) := by
  funext p
  simp only [push, avg, div_eq_mul_inv, ← sum_mul, sum_add_distrib]

theorem push_add (hy : ∀ x, 0 ≤ y x) {a b c : X} (hne : a ≠ b) (ha : f a = c)
    (hb : f b = c) : y a + y b ≤ push f y c := by
  rw [← sum_pair hne]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hy i)
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · simp [ha]
  · simp [mem_singleton.mp hp, hb]

/-- Each nontrivial fiber increases the sum of squares by at most 1. -/
theorem energy_push (cap : ∀ x, push f y x ≤ 1) (hy : ∀ x, 0 ≤ y x) :
    energy (push f y) ≤ energy y + loss f := by
  have bound (x : X) :
      (push f y x)^2 + (if x ∈ univ.image f then (1:ℚ) else 0) ≤
        (∑ p ∈ univ with f p = x, (y p)^2) + ∑ _p ∈ univ with f _p = x, (1:ℚ) := by
    let A := univ.filter (fun p => f p = x)
    change (∑ p ∈ A, y p)^2 + _ ≤ (∑ p ∈ A, (y p)^2) + ∑ _p ∈ A, (1:ℚ)
    by_cases h : x ∈ univ.image f
    · simp only [h, ↓reduceIte]
      obtain ⟨p,_,hp⟩ := mem_image.mp h
      have hm : p ∈ A := by simp [A,hp]
      by_cases big : 1 < A.card
      · have t : (∑ p ∈ A, y p)^2 ≤ 1 := by
          have h₀ : 0 ≤ ∑ p ∈ A, y p := push_nonneg hy f x
          have h₁ : ∑ p ∈ A, y p ≤ 1 := cap x
          nlinarith
        have two : (2:ℚ) ≤ A.card := by exact_mod_cast big
        rw [sum_const, nsmul_eq_mul]
        linarith only [t,two,sum_nonneg (s := A) (fun p _ => sq_nonneg (y p))]
      · have eq : A = {p} :=
          eq_singleton_iff_unique_mem.mpr ⟨hm,fun _ hq => card_le_one_iff.mp (by omega) hq hm⟩
        simp [eq]
    · have eq : A = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun p hp => h (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
      simp [eq,h]
  have all := sum_le_sum (s := univ) (fun p _ => bound p)
  rw [sum_add_distrib, sum_add_distrib, sum_fiberwise, sum_fiberwise, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr (subset_univ _), sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at all
  unfold energy loss
  rw [Nat.cast_sub (card_le_univ _)]
  linarith only [all]

omit [DecidableEq X] in
theorem midpoint (y z : X → ℚ) :
    4 * energy (avg y z) + energy (fun x => y x - z x) = 2 * energy y + 2 * energy z := by
  simp only [energy, avg, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {B T L H : ℕ}

/-- Self-map on the image realized by a word of length at most L. -/
def Returns (M : DFA α Q) (ι : X → Q) (L : ℕ) (f : X → X) : Prop :=
  ∃ w : List α, w.length ≤ L ∧ ∀ x, M.evalFrom (ι x) w = ι (f x)

omit [Fintype X] [DecidableEq X] in
theorem Returns.comp (hf : Returns M ι L f) (hg : Returns M ι H g) :
    Returns M ι (L+H) (g ∘ f) := by
  obtain ⟨w,hw,eq⟩ := hf
  obtain ⟨u,hu,eu⟩ := hg
  exact ⟨w++u, by rw [List.length_append]; omega, fun x => by
    rw [DFA.evalFrom_of_append, eq, eu]; rfl⟩

omit [Fintype X] [DecidableEq X] in
theorem Returns.mono (hf : Returns M ι L f) (h : L ≤ H) : Returns M ι H f :=
  hf.imp fun _ hw => ⟨hw.1.trans h,hw.2⟩

/-- For weights at time B, the total weight mergeable within time T is at most 1. -/
def Safe (M : DFA α Q) (ι : X → Q) (T B : ℕ) (y : X → ℚ) : Prop :=
  ∀ (l : ℕ) (g : X → X), Returns M ι l g → B+l ≤ T → ∀ z, push g y z ≤ 1

theorem Safe.cap (s : Safe M ι T B y) (h : B ≤ T) : ∀ z, y z ≤ 1 := by
  simpa using s 0 id ⟨[],le_rfl,fun _ => rfl⟩ (by omega)

theorem Safe.avg (s : Safe M ι T B y) (hf : Returns M ι L f) :
    Safe M ι T (B+L) (avg y (push f y)) := by
  intro l g hg h x
  rw [push_avg, chain]
  unfold CernyWeightedGrowth.avg
  linarith only [s l g hg (by omega) x, s _ _ (hf.comp hg) (by omega) x]

/-- Add the time cost to the sum of squares and maximize time B within this budget.
    The resulting weights are simultaneously stable under all short words with small rank drop. -/
theorem smooth (hX : 0 < Fintype.card X) (hT : 0 < T)
    (hy : ∀ x, 0 ≤ y x) (init : Safe M ι T 0 y) :
    ∃ (B : ℕ) (z : X → ℚ), 4*B ≤ T ∧ (∀ x, 0 ≤ z x) ∧ (∑ x, z x) = ∑ x, y x ∧
      Safe M ι T B z ∧
      ∀ L (f : X → X), 0 < L → 2*L ≤ T → Returns M ι L f →
        T * energy (fun x => z x - push f z x) ≤
          2*(T:ℚ)*loss f + 16*(Fintype.card X:ℚ)*L := by
  let m : ℚ := Fintype.card X
  have hm : 0 < m := by unfold m; positivity
  let ok (b : ℕ) := ∃ z : X → ℚ, (∀ x, 0 ≤ z x) ∧ (∑ x, z x) = ∑ x, y x ∧
    Safe M ι T b z ∧ 4*m*b + T*energy z ≤ m*T
  have zero : ok 0 := by
    have bound : energy y ≤ m := calc
      _ ≤ ∑ _x : X, (1:ℚ) := by
          apply sum_le_sum
          intro i _
          nlinarith [hy i,init.cap (Nat.zero_le T) i]
      _ = _ := by simp [m]
    exact ⟨y, hy, rfl, init, by
      rw [Nat.cast_zero]
      linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℚ) T)]⟩
  let times := (range (T+1)).filter ok
  obtain ⟨B,hB,mx⟩ := exists_max_image times id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),zero⟩⟩
  obtain ⟨z,hz,sz,safe,paid⟩ := (mem_filter.mp hB).2
  have time : 4*B ≤ T := by
    have c : (4:ℚ)*B ≤ T := by
      apply le_of_mul_le_mul_left _ hm
      have e : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [paid,mul_nonneg (Nat.cast_nonneg (α := ℚ) T) e]
    exact_mod_cast c
  refine ⟨B,z,time,hz,sz,safe,?_⟩
  intro L f lp room hf
  have room' : B+L ≤ T := by omega
  have high : m*T < 4*m*((B+L : ℕ):ℚ) + T*energy (avg z (push f z)) := by
    by_contra! low
    have ok' : ok (B+L) := by
      refine ⟨avg z (push f z),fun p => ?_,?_,safe.avg hf,low⟩
      · exact div_nonneg (add_nonneg (hz p) (push_nonneg hz f p)) (by norm_num)
      · simp only [avg,div_eq_mul_inv,← sum_mul,sum_add_distrib,total,sz]
        ring
    have h : B+L ≤ B := mx (B+L) (mem_filter.mpr ⟨mem_range.mpr (by omega), ok'⟩)
    omega
  rw [Nat.cast_add] at high
  have change := energy_push (safe L f hf room') hz
  change (T:ℚ) * _ ≤ 2*(T:ℚ)*loss f + 16*m*L
  linarith only [paid,high,congrArg (fun a => (T:ℚ)*a) (midpoint z (push f z)),
    mul_le_mul_of_nonneg_left change (Nat.cast_nonneg (α := ℚ) T)]

variable {r d : ℚ}

omit [DecidableEq X] in
/-- If the total weight is at least 2r|X|, some row's neighborhood still contains a point of weight exceeding r.
    The choice of word may vary by row. -/
theorem neighbor (hX : 0 < Fintype.card X) (hr : 0 < r) (hd : 0 ≤ d)
    (size : 2*r*Fintype.card X ≤ ∑ x, y x)
    (deg : ∀ x, d ≤ ((graph M ι H x).card : ℚ))
    (z : X → X → ℚ)
    (near : ∀ x, energy (fun p => y p - z x p) < r^2*d) :
    ∃ x p, p ∈ graph M ι H x ∧ r < z x p := by
  by_contra! small
  let a (p : X) := max (y p-r) 0 ^ 2
  have pos (p : X) : 0 ≤ a p := sq_nonneg _
  have low : r^2 * Fintype.card X ≤ ∑ p, a p := by
    have h : ∑ p, (2*r*y p - 3*r^2) ≤ ∑ p, a p := by
      apply sum_le_sum
      intro p _
      unfold a
      rcases le_total 0 (y p-r) with hy | hy
      · rw [max_eq_left hy]
        nlinarith only [sq_nonneg (y p-2*r)]
      · rw [max_eq_right hy]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hr.le hy, sq_nonneg r]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ,nsmul_eq_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_left size hr.le]
  have row (x : X) : ∑ p ∈ graph M ι H x, a p < r^2*d := by
    refine lt_of_le_of_lt ?_ (near x)
    calc
      _ ≤ ∑ p ∈ graph M ι H x, (y p-z x p)^2 := by
        apply sum_le_sum
        intro p hp
        unfold a
        rcases le_total 0 (y p-r) with hy | hy
        · rw [max_eq_left hy]
          exact pow_le_pow_left₀ hy (sub_le_sub_left (small x p hp) _) _
        · rw [max_eq_right hy]
          simpa using sq_nonneg (y p - z x p)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have high : ∑ x, ∑ p ∈ graph M ι H x, a p < ∑ _x : X, r^2*d := by
    apply sum_lt_sum
    · exact fun x _ => (row x).le
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ : Finset X).card by simpa using hX)
    exact ⟨x,hx,row x⟩
  have count : ∑ x, ∑ p ∈ graph M ι H x, a p =
      ∑ p, ((graph M ι H p).card:ℚ) * a p := by
    simp only [graph,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← nsmul_eq_mul, ← sum_const]
    simp only [sum_filter]
    apply sum_congr rfl
    intro x _
    exact if_congr (and_congr ne_comm ⟨Merges.symm,Merges.symm⟩) rfl rfl
  have le : ∑ p, d*a p ≤ ∑ p, ((graph M ι H p).card:ℚ) * a p :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (deg p) (pos p)
  rw [count,sum_const,card_univ,nsmul_eq_mul] at high
  rw [← mul_sum] at le
  linarith only [high,le,mul_le_mul_of_nonneg_left low hd]

variable [Fintype Q]

omit [DecidableEq X] in
/-- Merge two specified states with a single word and send them to a specified target state. -/
theorem join (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    {x p : X} (adj : p ∈ graph M ι H x) (z : X) :
    ∃ g : X → X, Returns M ι (H+Fintype.card Q+v.length) g ∧ g x = z ∧ g p = z := by
  obtain ⟨_,u,hu,merge⟩ := mem_graph.mp adj
  let q := M.evalFrom (ι x) u
  obtain ⟨a,ha⟩ := core.onto z
  obtain ⟨w,hw⟩ := sc q a
  obtain ⟨b,hb,hit⟩ := short_detect M {q} id
    (fun t => if t = a then 1 else 0) ⟨w,by simp [hw]⟩
  have reach : M.evalFrom (M.evalFrom (ι x) u) b = a := by simpa [q] using hit
  refine ⟨fun i => π (M.evalFrom (M.evalFrom (ι i) u) b), ⟨u++b++v, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · intro i
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, core.factor]
  · simp only [reach,ha]
  · simp only [← merge,reach,ha]

/-- For any target state, at least weight a can be concentrated onto it within L steps. -/
def Ready (M : DFA α Q) (ι : X → Q) (y : X → ℚ) (a : ℚ) (L : ℕ) : Prop :=
  ∀ x : X, ∃ f : X → X, Returns M ι L f ∧ a ≤ push f y x

theorem grow (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 < r) (hd : 0 ≤ d) (hy : ∀ x, 0 ≤ y x)
    (size : 2*r*Fintype.card X ≤ ∑ x, y x)
    (deg : ∀ x, d ≤ ((graph M ι H x).card : ℚ))
    (stable : ∀ f, Returns M ι L f → energy (fun p => y p - push f y p) < r^2*d)
    {a : ℚ} (ready : Ready M ι y a L) {L' : ℕ}
    (cost : L+H+Fintype.card Q+v.length ≤ L') :
    Ready M ι y (a+r) L' := by
  choose f hf mass using ready
  have hX := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨π M.start⟩)
  obtain ⟨x,p,adj,gt⟩ := neighbor hX hr hd size deg
    (fun i => push (f i) y) (fun i => stable _ (hf i))
  intro z
  obtain ⟨g,hg,gx,gp⟩ := join core sc adj z
  refine ⟨g ∘ f x, ((hf x).comp hg).mono (by omega),?_⟩
  rw [← chain]
  exact (add_le_add (mass x) gt.le).trans
    (push_add (push_nonneg hy _) (mem_graph.mp adj).1.symm gx gp)

/-- Conditions on stage lengths, minimum degree of the merge graph, and rank loss of short return words.
    The required neighborhood size may vary across stages. -/
structure Schedule (M : DFA α Q) (ι : X → Q) (v : List α) (T : ℕ) (r : ℚ)
    (k : ℕ) (L H : ℕ → ℕ) (d : ℕ → ℚ) : Prop where
  pos : 0 < T
  threshold : 0 < r
  endpt : 1 < (k:ℚ)*r
  room : ∀ i ≤ k, 2*L i ≤ T
  cost : ∀ i < k, L i + H i + Fintype.card Q + v.length ≤ L (i+1)
  delay : ∀ i < k, 0 < L i
  nonneg : ∀ i < k, 0 ≤ d i
  degree : ∀ i < k, ∀ x, d i ≤ ((graph M ι (H i) x).card : ℚ)
  small : ∀ i < k, ∀ f, Returns M ι (L i) f →
    2*(T:ℚ)*loss f + 16*(Fintype.card X:ℚ)*L i < T*(r^2*d i)

variable {k : ℕ} {l h : ℕ → ℕ} {δ : ℕ → ℚ}

theorem impossible (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (s : Schedule M ι v T r k l h δ) (hy : ∀ x, 0 ≤ y x)
    (size : 2*r*Fintype.card X ≤ ∑ x, y x) (init : Safe M ι T 0 y) : False := by
  have hX := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨π M.start⟩)
  obtain ⟨b,z,time,hz,eq,safe,near⟩ := smooth hX s.pos hy init
  have build (i : ℕ) (hi : i ≤ k) : Ready M ι z (i*r) (l i) := by
    induction i with
    | zero =>
      intro x
      refine ⟨id,⟨[],Nat.zero_le _,fun _ => rfl⟩,?_⟩
      simpa using hz x
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      apply grow core sc s.threshold (s.nonneg i hi) hz (size.trans eq.ge)
        (s.degree i hi) _ (ih (by omega)) (s.cost i hi)
      intro f hf
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℚ) T)
      exact (near _ f (s.delay i hi) (s.room i (by omega)) hf).trans_lt (s.small i hi f hf)
  obtain ⟨f,hf,mass⟩ := build k le_rfl (π M.start)
  have room := s.room k le_rfl
  exact s.endpt.not_ge (mass.trans (safe _ _ hf (by omega) _))

omit [Fintype Q] in
/-- The indicator function of a set incompressible by any single word satisfies the initial Safe condition. -/
theorem indicator {A : Finset X}
    (frozen : ∀ f, Returns M ι T f → A.card ≤ (A.image f).card) :
    Safe M ι T 0 (fun x => if x ∈ A then 1 else 0) := by
  intro l g hg hl z
  have inj := card_image_iff.mp (card_image_le.antisymm (frozen g (hg.mono (by omega))))
  rw [push,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le_one.mpr
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨a,b⟩ := mem_filter.mp hp
  obtain ⟨c,d⟩ := mem_filter.mp hq
  exact inj b d ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)

/-- The same schedule applies to every large subset of the image. -/
theorem drop_core (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (s : Schedule M ι v T r k l h δ) (A : Finset X)
    (big : 2*r*Fintype.card X ≤ A.card) :
    ∃ f, Returns M ι T f ∧ (A.image f).card < A.card := by
  by_contra! frozen
  apply impossible core sc s _ _ (indicator frozen)
  · intro x; split <;> norm_num
  · rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (subset_univ _),
      sum_const,nsmul_eq_mul,mul_one]
    exact big

variable [DecidableEq Q]

/-- Map any set back into X using v, including the case where this alone compresses it. -/
theorem drop_set (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (s : Schedule M ι v T r k l h δ) (S : Finset Q)
    (big : 2*r*Fintype.card X ≤ S.card) :
    ∃ u : List α, u.length ≤ v.length+T ∧ (run M S u).card < S.card := by
  by_cases small : (S.image π).card < S.card
  · exact ⟨v, by omega, by rwa [← core.run_image,card_image_of_injective _ core.inj]⟩
  have eq := card_image_le.antisymm (le_of_not_gt small)
  obtain ⟨f,⟨w,hw,act⟩,lt⟩ := drop_core core sc s (S.image π) (eq.symm ▸ big)
  refine ⟨v++w,by rw [List.length_append]; omega,?_⟩
  have iden : run M S (v++w) = ((S.image π).image f).image ι := by
    rw [run_append, ← core.run_image, run]
    simp only [image_image,Function.comp_def,act]
  rw [iden,card_image_of_injective _ core.inj]
  exact lt.trans_eq eq

open CernyFixedDepth

/-- If the per-state cost can be paid, any word with large remaining rank can be extended. -/
theorem progress (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (s : Schedule M ι v T r k l h δ) {q b : ℕ} (price : q*(v.length+T) ≤ b)
    (w : List α) (big : 2*r*Fintype.card X ≤ (states M w).card) :
    Progress M q b w := by
  obtain ⟨u,hu,small⟩ := drop_set core sc s (states M w) big
  have lt : rest M (w++u) < rest M w := by
    have ne := card_pos.mpr (states_nonempty M (w++u))
    change (run M (run M univ w) u).card < (run M univ w).card at small
    rw [← run_append] at small
    unfold rest
    unfold states at *
    omega
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at h
  refine ⟨[],u,lt,?_⟩
  simp only [List.length_nil,zero_add,List.nil_append]
  have fee := (Nat.mul_le_mul_left q hu).trans price
  omega

/-- The term An in the per-step cost appears only in the quadratic term of the final bound. -/
theorem fixed (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (s : Schedule M ι v T r k l h δ) (hs : Sync M) {j A : ℕ} (hj : 0 < j)
    (ratio : 2*r*Fintype.card X*j ≤ Fintype.card Q)
    (price : 2*j*(v.length+T) ≤ (Fintype.card Q)^2 + 2*j*A*Fintype.card Q) :
    ∃ w : List α, j*w.length ≤ (Fintype.card Q)^3 + j*A*(Fintype.card Q)^2 ∧
      ∃ z, ∀ x, M.evalFrom x w = z := by
  apply fixed_bound hs j A hj
  dsimp only
  intro w _ large
  apply progress core sc s price
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < j by positivity)
  refine ratio.trans ?_
  have c := Nat.mul_le_mul_left j (Nat.sub_le (states M w).card 1)
  rw [mul_comm ((states M w).card:ℚ)]
  exact_mod_cast (large.le.trans c)

end CernyWeightedGrowth
