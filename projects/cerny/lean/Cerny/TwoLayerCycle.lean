module

public import Cerny.TwoLayers
public import Cerny.Rotation
public import Cerny.Chain

/-!
# Reset words when extra cycles remain outside the cycle and chain

`Family.short_reset` proves Theorem 2 of `research/cerny/two-layers.md`.
No letter is assumed to traverse all weight-2 points outside the cycle.

* `next` in `Branch` is the permutation obtained by temporarily reconnecting the tail to the head.
  The actual transition from the tail back to the cycle is defined by `Branch.step`.
* `Family.first` represents the shortest reach from the cycle to a specified set.
  Its preimage preserves weight, and the subsequent `gain` preimage increases weight by 1.
* `Family.solve_large` handles cycles of size at least 4 and the case of multiple heads.
  `Schedule.solve` handles cycles of size 3 with a common head.
-/

@[expose] public section

namespace CernyBridge.TwoLayerCycle

open Finset Sum CernyMass.TwoLayers

variable {k : ℕ} {α ι : Type}

section General

variable {m : ℕ} [NeZero m]

abbrev State (m k : ℕ) := ZMod m ⊕ Fin k
abbrev Zone (m k : ℕ) := Finset (State m k)

/-- Weight assigning 1 to cycle points and 2 to outer points. -/
def W (S : Zone m k) := S.toLeft.card + 2 * S.toRight.card

def ringSet (m k : ℕ) [NeZero m] : Zone m k := univ.disjSum ∅

@[simp] theorem inl_ring (x : ZMod m) : (inl x : State m k) ∈ ringSet m k := by
  simp only [ringSet, inl_mem_disjSum, mem_univ]

@[simp] theorem inr_ring (z : Fin k) : (inr z : State m k) ∉ ringSet m k := by
  simp only [ringSet, inr_mem_disjSum, notMem_empty, not_false_eq_true]

@[simp] theorem size_ring : (ringSet m k).card = m := by
  rw [ringSet, card_disjSum, card_empty, card_univ, ZMod.card, add_zero]

theorem n_states : Fintype.card (State m k) = m + k := by
  simp [State, ZMod.card]

section Weight

variable {S T : Zone m k}

omit [NeZero m] in
theorem right_le (S : Zone m k) : S.toRight.card ≤ k := by
  simpa using card_le_univ S.toRight

theorem left_le (S : Zone m k) : S.toLeft.card ≤ m := by
  simpa [ZMod.card] using card_le_univ S.toLeft

theorem W_top (h : W S = m + 2*k) : S = univ := by
  have := right_le S
  have := left_le S
  have := card_toLeft_add_card_toRight (u := S)
  apply eq_univ_of_card
  rw [n_states]
  unfold W at h
  omega

theorem W_compl (S : Zone m k) : W Sᶜ + W S = m + 2*k := by
  have hl : Sᶜ.toLeft = S.toLeftᶜ := by ext; simp
  have hr : Sᶜ.toRight = S.toRightᶜ := by ext; simp
  have := right_le S
  have := left_le S
  rw [W, hl, hr, card_compl, card_compl, Fintype.card_fin, ZMod.card, W]
  omega

end Weight

/-- Traverses L points in order c; on the remaining points, next may be any permutation. -/
structure Branch (m k : ℕ) where
  s : ZMod m
  r : ZMod m
  ne : s ≠ r
  base : Equiv.Perm (ZMod m)
  L : ℕ
  pos : 1 ≤ L
  le : L ≤ k
  c : ℕ → Fin k
  inj : ∀ i < L, ∀ j < L, c i = c j → i = j
  next : Equiv.Perm (Fin k)
  shift : ∀ j, j+1 < L → next (c j) = c (j+1)
  wrap : next (c (L-1)) = c 0

namespace Branch

variable (d : Branch m k)

def D := ({d.base.symm d.s, d.base.symm d.r} : Finset (ZMod m))

def head := d.c 0

def tail := d.c (d.L-1)

omit [NeZero m] in
theorem next_tail : d.next d.tail = d.head := d.wrap

omit [NeZero m] in
theorem D_card : d.D.card = 2 := card_pair (d.base.symm.injective.ne d.ne)

omit [NeZero m] in
theorem ends : d.tail = d.head ↔ d.L = 1 := by
  have := d.pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := d.inj (d.L-1) (by omega) 0 d.pos h
    omega
  · rw [tail, h]; rfl

def step : State m k → State m k
  | inl x => if x ∈ d.D then inr d.head else inl (d.base x)
  | inr z => if z = d.tail then inl d.s else inr (d.next z)

end Branch

/-- Specify A and the merging letters B; other letters may permute the outer layer. -/
structure Family (α ι : Type) (m k : ℕ) [NeZero m] where
  M : DFA α (State m k)
  A : α
  a : Equiv.Perm (Fin k)
  B : ι → α
  d : ι → Branch m k
  rotate : ∀ q, M.step q A = spin a q
  branch : ∀ b q, M.step q (B b) = (d b).step q
  letters : ∀ t, (∃ b, t = B b) ∨
    ∃ (f : ZMod m → ZMod m) (g : Equiv.Perm (Fin k)), ∀ q, M.step q t = Sum.map f g q
  reach : ∀ z : Fin k, ∃ (x : ZMod m) (w : List α), M.evalFrom (inl x) w = inr z
  cover : ∀ b, Covered (fun i => (d i).s) (fun i => (d i).r) (d b).D

namespace Family

variable (F : Family α ι m k)

abbrev pre (w : List α) (S : Zone m k) := back F.M w S

def gain (b : ι) (j : ℕ) := F.B b :: List.replicate j F.A

def G (b : ι) (j : ℕ) (S : Zone m k) := F.pre (F.gain b j) S

def Ready (S : Zone m k) : Prop :=
  ∃ b, (F.d b).tail ∈ S.toRight ∧ Aligned (F.d b).D S.toLeft

def CrossAt (P : Finset (ZMod m)) (l : ℕ) :=
  Cross (fun b => (F.d b).s) (fun b => (F.d b).r) P l

def Hits (b : ι) (j : ℕ) (S : Zone m k) : Prop :=
  (F.d b).s + (j : ZMod m) ∈ S.toLeft ∧ (F.d b).r + (j : ZMod m) ∉ S.toLeft

@[simp] theorem gain_length (b : ι) (j : ℕ) : (F.gain b j).length = j+1 := by simp [gain]

theorem pre_append (u v : List α) (S : Zone m k) :
    F.pre (u ++ v) S = F.pre u (F.pre v S) := back_append _ _ _ _

theorem B_left (b : ι) (S : Zone m k) (x : ZMod m) :
    x ∈ (F.pre [F.B b] S).toLeft ↔
      if x ∈ (F.d b).D then (F.d b).head ∈ S.toRight else (F.d b).base x ∈ S.toLeft := by
  by_cases hx : x ∈ (F.d b).D <;> simp [pre, F.branch, Branch.step, hx]

theorem B_right (b : ι) (S : Zone m k) (z : Fin k) :
    z ∈ (F.pre [F.B b] S).toRight ↔
      if z = (F.d b).tail then (F.d b).s ∈ S.toLeft else (F.d b).next z ∈ S.toRight := by
  by_cases hz : z = (F.d b).tail <;> simp [pre, F.branch, Branch.step, hz]

private theorem sum_mark {X : Type} [Fintype X] [DecidableEq X] (P : Finset X) :
    (∑ x : X, if x ∈ P then 1 else 0) = P.card := by
  rw [← sum_filter]; simp

theorem B_count (b : ι) (S : Zone m k) :
    (F.pre [F.B b] S).toLeft.card +
      (if (F.d b).s ∈ S.toLeft then 1 else 0) + (if (F.d b).r ∈ S.toLeft then 1 else 0) =
      S.toLeft.card + 2 * (if (F.d b).head ∈ S.toRight then 1 else 0) := by
  let d := F.d b
  let u := fun x => if x ∈ S.toLeft then 1 else 0
  let v := if d.head ∈ S.toRight then 1 else 0
  have h (x : ZMod m) :
      (if x ∈ (F.pre [F.B b] S).toLeft then 1 else 0) +
      (if x = d.base.symm d.s then u d.s else 0) +
      (if x = d.base.symm d.r then u d.r else 0) =
      u (d.base x) + (if x = d.base.symm d.s then v else 0) +
      (if x = d.base.symm d.r then v else 0) := by
    by_cases hs : x = (F.d b).base.symm (F.d b).s
    · subst x; simp [F.B_left, Branch.D, u, v, d, (F.d b).ne, add_comm]
    by_cases hr : x = (F.d b).base.symm (F.d b).r
    · subst x; simp [F.B_left, Branch.D, u, v, d, (F.d b).ne.symm, add_comm]
    simp [F.B_left, Branch.D, hs, hr, u, d]
  have he := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, u, sum_mark, sum_perm] at he
  rw [two_mul, ← add_assoc]; exact he

theorem B_mass (b : ι) (S : Zone m k) :
    W (F.pre [F.B b] S) + (if (F.d b).r ∈ S.toLeft then 1 else 0) =
    W S + (if (F.d b).s ∈ S.toLeft then 1 else 0) := by
  have h (z : Fin k) :
      (if z ∈ (F.pre [F.B b] S).toRight then 1 else 0) +
      (if z = (F.d b).tail then (if (F.d b).head ∈ S.toRight then 1 else 0) else 0) =
      (if (F.d b).next z ∈ S.toRight then 1 else 0) +
      (if z = (F.d b).tail then (if (F.d b).s ∈ S.toLeft then 1 else 0) else 0) := by
    by_cases hz : z = (F.d b).tail <;> simp [F.B_right, hz, Branch.next_tail, add_comm]
  have he := sum_congr (s₁ := univ) rfl (fun z _ => h z)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_mark, sum_perm] at he
  have := F.B_count b S
  unfold W
  omega

theorem spin_left (j : ℕ) (x : ZMod m) :
    F.M.evalFrom (inl x) (List.replicate j F.A) = inl (x + (j : ZMod m)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, F.rotate, spin, Sum.map_inl, ih]
    simp [add_assoc, add_comm (1 : ZMod m)]

theorem spin_right (j : ℕ) (z : Fin k) :
    F.M.evalFrom (inr z) (List.replicate j F.A) = inr (F.a^[j] z) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, F.rotate, spin, Sum.map_inr, ih,
      Function.iterate_succ_apply]

theorem spin_cards (j : ℕ) (S : Zone m k) :
    (F.pre (List.replicate j F.A) S).toLeft.card = S.toLeft.card ∧
    (F.pre (List.replicate j F.A) S).toRight.card = S.toRight.card := by
  let P : Core m k := (S.toLeft, S.toRight)
  have h : ((turn F.a)^[j] P).1 = (F.pre (List.replicate j F.A) S).toLeft := by
    ext x; rw [rotated_mem]; simp [P, pre, spin_left]
  have hz (i : ℕ) (U : Core m k) (z : Fin k) :
      z ∈ ((turn F.a)^[i] U).2 ↔ F.a^[i] z ∈ U.2 := by
    induction i generalizing z with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', turn_right, ih, Function.iterate_succ_apply]
  have h' : ((turn F.a)^[j] P).2 = (F.pre (List.replicate j F.A) S).toRight := by
    ext z; rw [hz]; simp [P, pre, spin_right]
  obtain ⟨hu,hv⟩ := rotated_cards F.a P j
  rw [← h, ← h', hu, hv]
  exact ⟨rfl, rfl⟩

theorem spin_mass (j : ℕ) (S : Zone m k) :
    W (F.pre (List.replicate j F.A) S) = W S := by
  rw [W, (F.spin_cards j S).1, (F.spin_cards j S).2, W]

theorem G_right (b : ι) (j : ℕ) (S : Zone m k) (z : Fin k) :
    z ∈ (F.G b j S).toRight ↔ if z = (F.d b).tail then
      (F.d b).s + (j : ZMod m) ∈ S.toLeft else
      F.a^[j] ((F.d b).next z) ∈ S.toRight := by
  by_cases hz : z = (F.d b).tail <;>
    simp [G, pre, gain, F.branch, Branch.step, hz, F.spin_left, F.spin_right]

variable {F} {b : ι} {j : ℕ}

theorem Hits.ready (h : F.Hits b j S) : F.Ready (F.G b j S) := by
  refine ⟨b, (F.G_right b j S _).mpr (by rw [ite_eq_left rfl]; exact h.1), ?_⟩
  intro x hx y hy
  simp [G, pre, gain, F.branch, Branch.step, hx, hy]

theorem Hits.tail (h : F.Hits b j S) : (F.d b).tail ∈ (F.G b j S).toRight :=
  (F.G_right b j S _).mpr (by rw [ite_eq_left rfl]; exact h.1)

theorem Hits.mass (h : F.Hits b j S) : W (F.G b j S) = W S + 1 := by
  let T := F.pre (List.replicate j F.A) S
  have hs : (F.d b).s ∈ T.toLeft := by simpa [T, pre, F.spin_left] using h.1
  have hr : (F.d b).r ∉ T.toLeft := by simpa [T, pre, F.spin_left] using h.2
  have he := F.B_mass b T
  rw [ite_eq_left hs, ite_eq_right hr, add_zero, show W T = W S from F.spin_mass _ _] at he
  exact (congrArg W (F.pre_append [F.B b] (List.replicate j F.A) S)).trans he

theorem Hits.count (h : F.Hits b j S) :
    (F.G b j S).toLeft.card + 1 =
      S.toLeft.card + 2 * (if F.a^[j] (F.d b).head ∈ S.toRight then 1 else 0) := by
  let T := F.pre (List.replicate j F.A) S
  have hs : (F.d b).s ∈ T.toLeft := by simpa [T, pre, F.spin_left] using h.1
  have hr : (F.d b).r ∉ T.toLeft := by simpa [T, pre, F.spin_left] using h.2
  have hp : (F.d b).head ∈ T.toRight ↔ F.a^[j] (F.d b).head ∈ S.toRight := by
    simp [T, pre, F.spin_right]
  have he := F.B_count b T
  have hw : T.toLeft.card = S.toLeft.card := (F.spin_cards j S).1
  simp only [hs, hr, ite_true, ite_false, add_zero, hp, hw] at he
  rw [G, show F.gain b j = [F.B b] ++ List.replicate j F.A from rfl, F.pre_append]
  exact he

end Family

omit [NeZero m] in
theorem empty_left {S : Zone m k} :
    S.toLeft = ∅ ↔ ∀ x, (inl x : State m k) ∉ S := by
  simp [eq_empty_iff_forall_notMem]

theorem compl_left (S : Zone m k) : Sᶜ.toLeft = S.toLeftᶜ := by ext; simp

theorem compl_right (S : Zone m k) : Sᶜ.toRight = S.toRightᶜ := by ext; simp

theorem full_cards {S : Zone m k} (h : S.toLeft = univ) : S.toLeft.card = m := by
  rw [h, card_univ, ZMod.card]

omit [NeZero m] in
theorem empty_card {S : Zone m k} (h : S.toLeft = ∅) : S.toLeft.card = 0 := by
  rw [h, card_empty]

theorem left_not_full {S : Zone m k} (h : S.toLeft ≠ univ) : S.toLeft.card < m :=
  (left_le S).lt_of_ne fun e => h (S.toLeft.eq_univ_of_card (e.trans (ZMod.card m).symm))

omit [NeZero m] in
theorem left_pos {S : Zone m k} (h : S.toLeft ≠ ∅) : 0 < S.toLeft.card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr h)

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

/-! ## Return from the boundary and weight changes per letter -/

def touch (F : Family α ι m k) (S : Zone m k) (w : List α) :=
  Hit F.M (ringSet m k) S w

def first (F : Family α ι m k) (S : Zone m k) (w : List α) :=
  First F.M (ringSet m k) S w

def Different (F : Family α ι m k) :=
  ∃ i j, (F.d i).head ≠ (F.d j).head

theorem touch_iff : F.touch S w ↔ ∃ x, F.M.evalFrom (inl x) w ∈ S := by
  refine ⟨?_, fun ⟨x,h⟩ => ⟨inl x, inl_ring x,h⟩⟩
  rintro ⟨(_ | z), hx, he⟩
  · exact ⟨_, he⟩
  · exact (inr_ring z hx).elim

theorem of_head (b : ι) (h : (F.d b).head ∈ (F.pre w S).toRight) :
    F.touch S (F.B b :: w) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (F.d b).D.card by rw [Branch.D_card]; decide)
  apply touch_iff.mpr
  exact ⟨x, by simpa [F.branch, Branch.step, hx, pre] using h⟩

theorem now (b : ι) (h : (F.d b).head ∈ S.toRight) : F.touch S [F.B b] :=
  of_head b (w := []) (by simpa [pre] using h)

theorem first.one (h : F.touch S [F.B b]) (hl : S.toLeft = ∅) :
    F.first S [F.B b] := by
  refine ⟨h, ?_⟩
  intro v hv
  cases v with
  | nil =>
    obtain ⟨x,hx⟩ := touch_iff.mp (show F.touch S [] from hv)
    exact (empty_left.mp hl x hx).elim
  | cons => simp

theorem first.rest (hf : F.first S (F.B b :: w)) : (F.pre w S).toLeft = ∅ := by
  apply empty_left.mpr
  intro x hx
  exact Nat.not_succ_le_self _ (hf.2 w ⟨_, inl_ring x, mem_back.mp hx⟩)

theorem first.head (hf : F.first S (F.B b :: w)) :
    (F.d b).head ∈ (F.pre w S).toRight := by
  obtain ⟨x,hx⟩ := touch_iff.mp (show F.touch S _ from hf.1)
  rw [DFA.evalFrom_cons, F.branch, Branch.step] at hx
  split at hx
  · exact mem_toRight.mpr (mem_back.mpr hx)
  · exact (empty_left.mp hf.rest _ (mem_back.mpr hx)).elim

theorem first.replace (hf : F.first S (F.B b :: w)) (eq : (F.d e).head = (F.d b).head) :
    F.first S (F.B e :: w) :=
  ⟨of_head e (eq.symm ▸ hf.head), hf.2⟩

theorem first.find (hf : F.first S w) (hs : S.toLeft = ∅) :
    ∃ b u, w = F.B b :: u := by
  obtain ⟨x,hx⟩ := touch_iff.mp (show F.touch S _ from hf.1)
  cases w with
  | nil => exact (empty_left.mp hs _ hx).elim
  | cons t w =>
    rcases F.letters t with ⟨b,rfl⟩ | ⟨f,g,h⟩
    · exact ⟨b,w,rfl⟩
    rw [DFA.evalFrom_cons, h, Sum.map_inl] at hx
    exact (Nat.not_succ_le_self _) (hf.2 w ⟨_, inl_ring (f x), hx⟩) |>.elim

theorem exists_first (F : Family α ι m k) (hl : S.toLeft = ∅) (ht : 0 < S.toRight.card) :
    ∃ w, F.first S w ∧ w.length + S.toRight.card ≤ k+1 := by
  obtain ⟨z,hz⟩ := card_pos.mp ht
  obtain ⟨x,w,h⟩ := F.reach z
  have hd : Disjoint (ringSet m k) S := by
    apply disjoint_left.mpr
    rintro (x | y) hx
    · exact empty_left.mp hl x
    · exact (inr_ring _ hx).elim
  obtain ⟨v,hv,hc⟩ := first_exists (M := F.M) hd
    ⟨w, inl x, inl_ring x, h.symm ▸ mem_toRight.mp hz⟩
  rw [size_ring, n_states] at hc
  exact ⟨v,hv,by have := card_toRight_le (u := S); omega⟩

theorem first.faster (hf : F.first S w) (hd : F.Different) (hl : S.toLeft = ∅) :
    w.length ≤ 1 ∨ w.length + S.toRight.card ≤ k := by
  obtain ⟨b,e,ne⟩ := hd
  let D : Finset (State m k) := {inr (F.d b).head, inr (F.d e).head}
  have hc : D.card = 2 := card_pair (fun h => ne (Sum.inr.inj h))
  have hdis : Disjoint (ringSet m k) S := by
    apply disjoint_left.mpr
    rintro (x | z) hx
    · exact empty_left.mp hl x
    · exact (inr_ring z hx).elim
  have hsep : Disjoint (ringSet m k) D := by
    simp [D, disjoint_insert_right]
  have step (i : ι) : ∃ x ∈ ringSet m k, ∃ a, F.M.step x a = inr (F.d i).head := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F.d i).D.card by rw [Branch.D_card]; decide)
    exact ⟨inl x, inl_ring _, F.B i, by simp [F.branch, Branch.step, hx]⟩
  have h := First.via_heads hf hdis hsep (by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact step b
    · rw [mem_singleton.mp h]; exact step e)
  rw [size_ring, n_states, hc] at h
  have := card_toRight_le (u := S)
  omega

theorem pre_compl (F : Family α ι m k) (w : List α) (S : Zone m k) :
    F.pre w Sᶜ = (F.pre w S)ᶜ := by ext; simp [pre]

theorem neutral (F : Family α ι m k) (t : α) (hl : S.toLeft = ∅) :
    W (F.pre [t] S) = W S := by
  rcases F.letters t with ⟨b,rfl⟩ | ⟨f,g,h⟩
  · simpa [hl] using F.B_mass b S
  have left : (F.pre [t] S).toLeft = ∅ := by
    apply empty_left.mpr
    intro x hx
    exact empty_left.mp hl (f x) (by simpa [pre, h] using hx)
  have right : (F.pre [t] S).toRight.card = S.toRight.card := by
    apply card_bij (fun x _ => g x)
    · intro x hx; simpa [pre,h] using hx
    · exact fun _ _ _ _ he => g.injective he
    · intro y hy
      exact ⟨g.symm y, by simpa [pre,h] using hy, g.apply_symm_apply y⟩
  rw [W, W, left, right, hl]

/-- Taking preimages one letter at a time from the right increases weight by 0 or 1 at each step. -/
def Rises (F : Family α ι m k) : List α → Zone m k → Prop
  | [], _ => True
  | t :: v, S => Rises F v S ∧ (W (F.pre (t::v) S) = W (F.pre v S) ∨
      W (F.pre (t::v) S) = W (F.pre v S) + 1)

/-- States that weight is preserved across a sequence of preimages. -/
def Flat (F : Family α ι m k) (w : List α) (S : Zone m k) :=
  F.Rises w S ∧ W (F.pre w S) = W S

theorem flat_nil (F : Family α ι m k) (S : Zone m k) : F.Flat [] S :=
  ⟨trivial, by rw [show F.pre [] S = S by ext; simp [pre]]⟩

theorem Rises.append {u : List α} (h : F.Rises u (F.pre w S)) (hw : F.Rises w S) :
    F.Rises (u ++ w) S := by
  induction u with
  | nil => exact hw
  | cons t u ih =>
    rw [Rises] at h
    rw [List.cons_append,Rises]
    refine ⟨ih h.1,?_⟩
    rw [← List.cons_append, F.pre_append, F.pre_append u]
    exact h.2

theorem Rises.step (h : F.Rises w S) (v : List α) (t : α) (u : List α)
    (he : w = v ++ t :: u) :
    W (F.pre (t::u) S) = W (F.pre u S) ∨ W (F.pre (t::u) S) = W (F.pre u S)+1 := by
  subst w
  induction v with
  | nil => exact h.2
  | cons _ _ ih => exact ih h.1

theorem spin_rises (F : Family α ι m k) (j : ℕ) (S : Zone m k) :
    F.Rises (List.replicate j F.A) S := by
  induction j with
  | zero => exact (F.flat_nil S).1
  | succ j ih =>
    rw [List.replicate_succ,Rises]
    exact ⟨ih,.inl (by rw [← List.replicate_succ,F.spin_mass,F.spin_mass])⟩

theorem Hits.rises (h : F.Hits b j S) : F.Rises (F.gain b j) S := by
  rw [gain,Rises]
  exact ⟨F.spin_rises _ _,.inr (by rw [F.spin_mass]; exact h.mass)⟩

theorem first.both (hf : F.first S w) : F.Flat w S ∧ F.Flat w Sᶜ := by
  have aux (u : List α) (h : ∀ v, F.touch S v → u.length ≤ v.length) :
      F.Flat u S ∧ F.Flat u Sᶜ := by
    induction u with
    | nil => exact ⟨F.flat_nil S,F.flat_nil Sᶜ⟩
    | cons a u ih =>
      have he : (F.pre u S).toLeft = ∅ := empty_left.mpr fun x hx =>
        Nat.not_succ_le_self _ (h u (touch_iff.mpr ⟨x, mem_back.mp hx⟩))
      have eq : W (F.pre (a::u) S) = W (F.pre u S) := by
        rw [show a::u = [a] ++ u from rfl, pre_append, neutral F a he]
      have eq' : W (F.pre (a::u) Sᶜ) = W (F.pre u Sᶜ) := by
        rw [F.pre_compl,F.pre_compl]
        have := W_compl (F.pre u S)
        have := W_compl (F.pre (a::u) S)
        omega
      obtain ⟨hu,hv⟩ := ih fun v hv => (Nat.le_succ _).trans (h v hv)
      exact ⟨⟨⟨hu.1,.inl eq⟩,eq.trans hu.2⟩,⟨⟨hv.1,.inl eq'⟩,eq'.trans hv.2⟩⟩
  exact aux w hf.2

theorem first.flat (h : F.first S w) : F.Flat w S := h.both.1

theorem first.highFlat (h : F.first Sᶜ w) : F.Flat w S := by
  simpa only [compl_compl] using h.both.2

theorem first.weight (hf : F.first S w) : W (F.pre w S) = W S := hf.flat.2

theorem first.low (hf : F.first S (F.B b :: w)) : (F.pre (F.B b :: w) S).toLeft = (F.d b).D := by
  rw [show F.B b :: w = [F.B b] ++ w from rfl, pre_append]
  ext x
  rw [B_left]
  by_cases h : x ∈ (F.d b).D <;> simp only [h, ite_true, ite_false, hf.rest, hf.head, notMem_empty]

theorem first.high (hf : F.first Sᶜ (F.B b :: w)) :
    (F.pre (F.B b :: w) S).toLeft = univ \ (F.d b).D := by
  have h := hf.low
  rw [F.pre_compl, compl_left] at h
  ext x
  simp [← h]

theorem seed_rises (F : Family α ι m k) (b : ι) :
    F.Rises [F.B b] {inr (F.d b).head} :=
  (first.one (F := F) (now b (by simp)) (by ext; simp)).flat.1

theorem seed (F : Family α ι m k) (b : ι) :
    let S : Zone m k := {inr (F.d b).head}
    (F.pre [F.B b] S).toLeft = (F.d b).D ∧ (F.pre [F.B b] S).toRight = ∅ ∧
    W (F.pre [F.B b] S) = 2 := by
  intro S
  have h : F.first S [F.B b] := first.one (F := F) (now b (by simp [S])) (by ext; simp [S])
  have hw : W S = 2 := by
    have hl : S.toLeft = ∅ := by ext; simp [S]
    have hr : S.toRight = {(F.d b).head} := by ext; simp [S]
    rw [W, hl, hr, card_empty, card_singleton]
  have hm := h.weight.trans hw
  have hl := h.low
  have hc := (F.d b).D_card
  exact ⟨hl, card_eq_zero.mp (by unfold W at hm; rw [hl] at hm; omega), hm⟩

end Family

theorem high_card (d : Branch m k) : (univ \ d.D).card = m - 2 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, d.D_card]

omit [NeZero m] in
theorem single_out (d : Branch m k) {q : ZMod m} (h : Aligned d.D {q}) :
    q ∉ d.D := by
  intro hq
  have hs : d.D ⊆ {q} := fun y hy => (h q hq y hy).mp (mem_singleton_self _)
  have := card_le_card hs
  rw [d.D_card, card_singleton] at this
  omega

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

/-! ## Weight increase from merging pairs and complements -/

def Fast (F : Family α ι m k) := ∃ b, F.CrossAt (F.d b).D (m-1)

def FastHigh (F : Family α ι m k) := ∃ b, F.CrossAt (univ \ (F.d b).D) (m-1)

theorem same (hd : ¬F.Different) (b e : ι) : (F.d b).head = (F.d e).head :=
  by_contradiction fun h => hd ⟨b,e,h⟩

theorem Ready.pos (h : F.Ready S) : 1 ≤ S.toRight.card := by
  obtain ⟨_,ha,_⟩ := h; exact card_pos.mpr ⟨_,ha⟩

theorem Ready.cross (h : F.Ready S) (hp : 0 < S.toLeft.card) (hu : S.toLeft.card < m) :
    F.CrossAt S.toLeft m := by
  obtain ⟨b,_,ha⟩ := h
  exact cross_covered (F.cover b) ha hp hu

theorem cross_D (F : Family α ι m k) (hm : 3 ≤ m) (b : ι) :
    F.CrossAt (F.d b).D m :=
  cross_covered (F.cover b) (fun _ hx _ hy => iff_of_true hx hy)
    (by rw [Branch.D_card]; decide) (by rw [Branch.D_card]; omega)

theorem cross_high (F : Family α ι m k) (hm : 3 ≤ m) (b : ι) :
    F.CrossAt (univ \ (F.d b).D) m := by
  have h := high_card (F.d b)
  exact cross_covered (F.cover b)
    (fun _ hx _ hy => iff_of_false (fun h => (mem_sdiff.mp h).2 hx)
      (fun h => (mem_sdiff.mp h).2 hy)) (by omega) (by omega)

theorem high_early (hm : 3 ≤ m) (h : ¬ F.Fast) (b : ι) :
    F.CrossAt (univ \ (F.d b).D) (m-1) :=
  cross_compl (F.cross_D hm b) (fun h' => h ⟨b,h'⟩)

theorem Ready.single (h : F.Ready S) (hm : 3 ≤ m) (hf : ¬ F.Fast)
    (hs : S.toLeft.card = 1) : F.CrossAt S.toLeft (m-1) := by
  obtain ⟨b,_,ha⟩ := h
  obtain ⟨q,hq⟩ := card_eq_one.mp hs
  rw [hq] at ha ⊢
  exact cross_single (fun i => (F.d i).ne) (F.cross_D hm b) (fun h' => hf ⟨b,h'⟩)
    (single_out (F.d b) ha)

theorem Ready.co_single (h : F.Ready S) (hm : 3 ≤ m) (hf : ¬ F.FastHigh)
    (hs : S.toLeft.card + 1 = m) : F.CrossAt S.toLeft (m-1) := by
  obtain ⟨b,_,ha⟩ := h
  let s := fun i => (F.d i).s
  let r := fun i => (F.d i).r
  have swap (P : Finset (ZMod m)) (j : ℕ) : Cross r s P j ↔ F.CrossAt (univ \ P) j := by
    simp only [CrossAt, Cross, mem_sdiff, mem_univ, true_and, not_not, r, s]
    simp only [and_comm]
  have hon : Cross r s (F.d b).D m := (swap _ _).mpr (F.cross_high hm b)
  have hoff : ¬ Cross r s (F.d b).D (m-1) := fun h => hf ⟨b, (swap _ _).mp h⟩
  obtain ⟨q,hq⟩ := card_eq_one.mp (show S.toLeftᶜ.card = 1 by
    rw [card_compl, ZMod.card]; omega)
  have ha' : Aligned (F.d b).D {q} := by
    rw [← hq]
    exact fun x hx y hy => by simp [ha x hx y hy]
  have hq' := (swap {q} (m-1)).mp
    (cross_single (fun i => (F.d i).ne.symm) hon hoff (single_out _ ha'))
  simpa [← hq] using hq'

/-- When targeting a single missing cycle point, the letter can be specified. -/
theorem pick (F : Family α ι m k) (b : ι) (hs : S.toLeft.card + 1 = m) :
    ∃ j, j < m ∧ F.Hits b j S := by
  obtain ⟨q,hq⟩ := card_eq_one.mp (show S.toLeftᶜ.card = 1 by
    rw [card_compl, ZMod.card]; omega)
  have ht : ∀ x, x ∉ S.toLeft ↔ x = q := by intro x; rw [← mem_compl, hq, mem_singleton]
  let j := (q - (F.d b).r).val
  have he : (F.d b).r + (j : ZMod m) = q := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  exact ⟨j,ZMod.val_lt _,by_contradiction fun h =>
    (F.d b).ne (add_right_cancel (((ht _).mp h).trans he.symm)),(ht _).mpr he⟩

theorem CrossAt.hits {l : ℕ} (h : F.CrossAt S.toLeft l) :
    ∃ i j, j + 1 ≤ l ∧ F.Hits i j S := h

theorem Hits.change (h : F.Hits b j S) :
    (F.G b j S).toLeft.card + 1 = S.toLeft.card ∨
    (F.G b j S).toLeft.card = S.toLeft.card + 1 := by
  have := h.count; split at this <;> omega

theorem Hits.miss (h : F.Hits b j S)
    (hd : (F.G b j S).toLeft.card + 1 = S.toLeft.card) :
    F.a^[j] (F.d b).head ∉ S.toRight := by
  have := h.count; split at this <;> first | assumption | omega

theorem Hits.include (h : F.Hits b j S)
    (hu : (F.G b j S).toLeft.card = S.toLeft.card + 1) :
    F.a^[j] (F.d b).head ∈ S.toRight := by
  have := h.count; split at this <;> first | assumption | omega

/-! ## Sum of lengths allowed for each increase -/

/-- Increase weight from S by 1; C counts a single step transferred across the boundary. -/
def Advance (F : Family α ι m k) (S : Zone m k)
    (I : Zone m k → Prop) (C : Zone m k → ℕ) (cost : ℕ) :=
  ∃ v, F.Rises v S ∧ W (F.pre v S) = W S + 1 ∧ F.Ready (F.pre v S) ∧ I (F.pre v S) ∧
    v.length + C (F.pre v S) ≤ cost

def Solved (F : Family α ι m k) :=
  ∃ w : List α, ∃ y, (∀ x, F.M.evalFrom x w = y) ∧ w.length ≤ (m+k-1)^2 ∧ F.Rises w {y}

variable {I : Zone m k → Prop} {C : Zone m k → ℕ} {cost : ℕ}

theorem Hits.advance (h : F.Hits b j S) (hi : I (F.G b j S))
    (hc : j+1+C (F.G b j S) ≤ cost) : F.Advance S I C cost :=
  ⟨F.gain b j,h.rises,h.mass,h.ready,hi,by rw [gain_length]; exact hc⟩

theorem Hits.recover (h : F.Hits b j (F.pre w S)) (hw : F.Flat w S)
    (hi : I (F.G b j (F.pre w S)))
    (hc : w.length + (j+1) + C (F.G b j (F.pre w S)) ≤ cost) :
    F.Advance S I C cost := by
  refine ⟨F.gain b j ++ w,h.rises.append hw.1, ?_⟩
  rw [F.pre_append, List.length_append, F.gain_length, add_comm (j+1)]
  exact ⟨h.mass.trans (congrArg (· + 1) hw.2),h.ready,hi,hc⟩

theorem solved_of_top {y : State m k} (hw : W (F.pre w {y}) = m+2*k)
    (hc : w.length ≤ (m+k-1)^2) (hr : F.Rises w {y}) : F.Solved :=
  ⟨w,y,fun z => mem_singleton.mp (mem_back.mp
    (show z ∈ F.pre w {y} by rw [W_top hw]; exact mem_univ _)),hc,hr⟩

/-- After the first step, increase from the merging pair to obtain a set of weight 3. -/
theorem start {l : ℕ} (h : F.CrossAt (F.d b).D l) :
    ∃ y w, F.Rises w {y} ∧ W (F.pre w {y}) = 3 ∧ (F.pre w {y}).toLeft.card = 1 ∧
      F.Ready (F.pre w {y}) ∧ w.length ≤ l+1 := by
  let y : State m k := inr (F.d b).head
  obtain ⟨hp,ht,hw⟩ := F.seed b
  rw [← hp] at h
  obtain ⟨e,j,hj,he⟩ := h.hits
  have hc := he.count
  rw [hp, ht, Branch.D_card, ite_eq_right (notMem_empty _)] at hc
  have hh : (F.G e j (F.pre [F.B b] {inr (F.d b).head})).toLeft.card = 1 := by omega
  refine ⟨y,F.gain e j ++ [F.B b],he.rises.append (F.seed_rises _),?_⟩
  rw [F.pre_append, List.length_append, gain_length, List.length_singleton]
  exact ⟨he.mass.trans (congrArg (· + 1) hw),hh,
    he.ready,by omega⟩

/-- Bound the length including the correction term C from after the first increase until reaching the whole set. -/
theorem solve (F : Family α ι m k) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (c : Bool) (I : Zone m k → Prop) (C : Zone m k → ℕ)
    (hs : ∃ y w, F.Rises w {y} ∧ W (F.pre w {y}) = 3 ∧ F.Ready (F.pre w {y}) ∧ I (F.pre w {y}) ∧
      w.length + C (F.pre w {y}) ≤ m+1)
    (ht : ∀ U, W U = m+2*k → 1 ≤ C U)
    (step : ∀ U, 3 ≤ W U → W U < m+2*k → F.Ready U → I U →
      F.Advance U I C (m + extra m k c (W U) + C U)) : F.Solved := by
  obtain ⟨y,w,hmw,hw,hr,hi,hc⟩ := hs
  have steps (i : ℕ) (lo : 3 ≤ i) (up : i ≤ m+2*k) :
      ∃ v, F.Rises v {y} ∧ W (F.pre v {y}) = i ∧ F.Ready (F.pre v {y}) ∧ I (F.pre v {y}) ∧
        v.length + C (F.pre v {y}) ≤ m+1 + ∑ t ∈ Ico 3 i, (m + extra m k c t) := by
    induction i, lo using Nat.le_induction with
    | base => exact ⟨w,hmw,hw,hr,hi,by simpa using hc⟩
    | succ i hi ih =>
      obtain ⟨v,hmv,hv,hr',hi',hc'⟩ := ih (by omega)
      obtain ⟨u,hmu,hu,hu',hu'',hl⟩ := step _ (by rw [hv]; exact hi) (by rw [hv]; omega) hr' hi'
      refine ⟨u++v,hmu.append hmv,?_⟩
      rw [F.pre_append, List.length_append, sum_Ico_succ_top hi]
      rw [hv] at hu hl
      exact ⟨hu,hu',hu'',by omega⟩
  obtain ⟨v,hmv,hv,_,_,hc'⟩ := steps _ (by omega) le_rfl
  have h3 : extra m k c 3 = 0 := by
    unfold extra
    apply sum_eq_zero
    intro i _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [sum_eq_sum_Ico_succ_bot (show 3 < m+2*k by omega), h3, show 3 + 1 = 4 from rfl] at hc'
  have := sum_budget hm hk c
  have := ht _ hv
  exact solved_of_top hv (by omega) hmv

theorem restore (F : Family α ι m k) (hl : S.toLeft = ∅) (ht : 0 < S.toRight.card) :
    ∃ b v, F.first S (F.B b :: v) := by
  obtain ⟨w,hw,_⟩ := F.exists_first hl ht
  obtain ⟨b,u,rfl⟩ := hw.find hl
  exact ⟨b,u,hw⟩

theorem restore_as (hd : ¬F.Different) (b : ι) (hl : S.toLeft = ∅) (ht : 0 < S.toRight.card) :
    ∃ v, F.first S (F.B b :: v) := by
  obtain ⟨e,u,hu⟩ := F.restore hl ht
  exact ⟨u,hu.replace (same hd b e)⟩

theorem first.len (h : F.first S w) (hl : S.toLeft = ∅) (ht : 0 < S.toRight.card) :
    w.length + S.toRight.card ≤ k+1 := by
  obtain ⟨v,hv,hc⟩ := F.exists_first hl ht
  have := h.2 v hv.1
  omega

theorem first.lowCross {l : ℕ} (h : F.first S (F.B b :: w)) (hc : F.CrossAt (F.d b).D l) :
    ∃ e j, j + 1 ≤ l ∧ F.Hits e j (F.pre (F.B b :: w) S) := by
  rw [← h.low] at hc; exact hc.hits

theorem first.highCross {l : ℕ} (h : F.first Sᶜ (F.B b :: w))
    (hc : F.CrossAt (univ \ (F.d b).D) l) :
    ∃ e j, j + 1 ≤ l ∧ F.Hits e j (F.pre (F.B b :: w) S) := by
  rw [← h.high] at hc; exact hc.hits

theorem first.lowCount (h : F.first S (F.B b :: w)) :
    (F.pre (F.B b :: w) S).toLeft.card = 2 := by rw [h.low, Branch.D_card]

theorem first.highCount (h : F.first Sᶜ (F.B b :: w)) :
    (F.pre (F.B b :: w) S).toLeft.card = m-2 := by rw [h.high, high_card]

omit [NeZero m] in
theorem low_cost (c : Bool) (hs : 3 ≤ W S) (he : S.toLeft = ∅) :
    k - S.toRight.card + (if c then 0 else 1) ≤ extra m k c (W S) := by
  have hw : W S = 2 * S.toRight.card := by simp [W,he]
  rw [hw]; exact low_extra c (by omega) (right_le S)

theorem high_cost (c : Bool) (hr : F.Ready S) (hs : W S < m+2*k) (hu : S.toLeft = univ) :
    S.toRight.card - 1 + (if c then 1 else 0) ≤ extra m k c (W S) := by
  have hw : W S = m+2*S.toRight.card := by rw [W,full_cards hu]
  rw [hw]; exact high_extra c hr.pos (by omega)

theorem high_args (hs : W S < m+2*k) (hu : S.toLeft = univ) :
    Sᶜ.toLeft = ∅ ∧ 0 < Sᶜ.toRight.card ∧ Sᶜ.toRight.card + S.toRight.card = k := by
  rw [compl_left,hu,compl_univ,compl_right,card_compl,Fintype.card_fin]
  rw [W,full_cards hu] at hs
  exact ⟨rfl, by omega, by omega⟩

/-- Return from the empty side when one side of the merging pair saves 1 step. -/
theorem fast_low (hm : 3 ≤ m) (hf : F.Fast) (hr : F.Ready S) (he : S.toLeft = ∅) :
    ∃ b w e j, F.first S (F.B b :: w) ∧ F.Hits e j (F.pre (F.B b :: w) S) ∧
      (F.B b :: w).length + (j+1) ≤ m + (k - S.toRight.card) := by
  obtain ⟨i,hi⟩ := hf
  by_cases hd : F.Different
  · by_cases ht : S.toRight.card = k
    · have ha := first.one (F := F) (now i (by
        rw [S.toRight.eq_univ_of_card (by simpa using ht)]; exact mem_univ _)) he
      obtain ⟨e,j,hj,hh⟩ := ha.lowCross hi
      exact ⟨i,[],e,j,ha,hh,by simp; omega⟩
    obtain ⟨b,w,ha⟩ := F.restore he hr.pos
    obtain ⟨e,j,hj,hh⟩ := ha.lowCross (F.cross_D hm b)
    have := ha.faster hd he
    have := right_le S
    exact ⟨b,w,e,j,ha,hh,by omega⟩
  obtain ⟨w,ha⟩ := restore_as hd i he hr.pos
  obtain ⟨e,j,hj,hh⟩ := ha.lowCross hi
  have := ha.len he hr.pos
  exact ⟨i,w,e,j,ha,hh,by omega⟩

theorem fast_high (hm : 3 ≤ m) (hr : F.Ready S) (hs : W S < m+2*k)
    (hu : S.toLeft = univ) (hd : F.Different ∨ F.FastHigh) :
    ∃ b w e j, F.first Sᶜ (F.B b :: w) ∧ F.Hits e j (F.pre (F.B b :: w) S) ∧
      (F.B b :: w).length + (j+1) ≤ m + S.toRight.card := by
  obtain ⟨hl,ht,hc⟩ := high_args hs hu
  by_cases hx : F.Different
  · obtain ⟨b,w,ha⟩ := F.restore hl ht
    obtain ⟨e,j,hj,hh⟩ := ha.highCross (F.cross_high hm b)
    have := ha.faster hx hl
    have := hr.pos
    exact ⟨b,w,e,j,ha,hh,by omega⟩
  obtain ⟨b,hb⟩ := hd.resolve_left hx
  obtain ⟨w,ha⟩ := restore_as hx b hl ht
  obtain ⟨e,j,hj,hh⟩ := ha.highCross hb
  have := ha.len hl ht
  exact ⟨b,w,e,j,ha,hh,by omega⟩

/-- There is a short increase from D; if the full-side return is long, reserve 1 step just beforehand. -/
theorem solve_fast (hm : 3 ≤ m) (hk : 1 ≤ k) (hf : F.Fast) (hm' : F.Different ∨ 4 ≤ m) :
    F.Solved := by
  classical
  let C (S : Zone m k) := if S.toLeft.card = m ∧ ¬(F.Different ∨ F.FastHigh) then 2 else 1
  have one (S : Zone m k) (h : S.toLeft.card ≠ m ∨ F.Different ∨ F.FastHigh) : C S = 1 :=
    ite_eq_right (fun h' => h'.2 (h.resolve_left (not_not.mpr h'.1)))
  have up (S : Zone m k) : C S ≤ 2 := by unfold C; split <;> decide
  have lo (S : Zone m k) : 1 ≤ C S := by unfold C; split <;> decide
  refine F.solve hm hk true (fun _ => True) C ?_ (fun S _ => lo S) ?_
  · obtain ⟨_,hi⟩ := hf
    obtain ⟨y,w,hmw,hw,hp,hr,hc⟩ := start hi
    exact ⟨y,w,hmw,hw,hr,trivial,by rw [one _ (.inl (by omega))]; omega⟩
  intro S hs hu hr _
  have := lo S
  by_cases he : S.toLeft = ∅
  · obtain ⟨b,w,e,j,ha,hg,hc⟩ := fast_low hm hf hr he
    have := low_cost true hs he
    have := ha.lowCount
    have := hg.change
    have h' := one (F.G e j (F.pre (F.B b :: w) S)) (by
      rcases hm' with hd | h
      · exact .inr (.inl hd)
      · exact .inl (by omega))
    exact hg.recover ha.flat trivial (by omega)
  by_cases ht : S.toLeft = univ
  · have hcost := high_cost true hr hu ht
    simp at hcost
    have := hr.pos
    by_cases hx : F.Different ∨ F.FastHigh
    · obtain ⟨b,w,e,j,ha,hg,hc⟩ := fast_high hm hr hu ht hx
      exact hg.recover ha.highFlat trivial (by rw [one _ (.inr hx)]; omega)
    obtain ⟨hl,hp,ht'⟩ := high_args hu ht
    obtain ⟨b,w,ha⟩ := F.restore hl hp
    obtain ⟨e,j,hj,hg⟩ := ha.highCross (F.cross_high hm b)
    have := ha.len hl hp
    have := ha.highCount
    have := hg.change
    have h' := one (F.G e j (F.pre (F.B b :: w) S)) (.inl (by omega))
    have : C S = 2 := ite_eq_left ⟨full_cards ht, hx⟩
    exact hg.recover ha.highFlat trivial (by omega)
  have hp := left_not_full ht
  by_cases hx : S.toLeft.card + 1 = m ∧ ¬(F.Different ∨ F.FastHigh)
  · obtain ⟨b,j,hj,hg⟩ := (hr.co_single hm (fun h => hx.2 (.inr h)) hx.1).hits
    have := up (F.G b j S)
    exact hg.advance trivial (by omega)
  obtain ⟨b,j,hj,hg⟩ := (hr.cross (left_pos he) hp).hits
  have := hg.change
  have h' : C (F.G b j S) = 1 := ite_eq_right (fun h => hx ⟨by omega,h.2⟩)
  exact hg.advance trivial (by omega)

/-- Even if the increase from D is slow, having distinct heads keeps the distance to the boundary short. -/
theorem solve_different [Nonempty ι] (hm : 3 ≤ m) (hk : 1 ≤ k) (hf : ¬F.Fast)
    (hd : F.Different ∨ k = 1) : F.Solved := by
  let C (S : Zone m k) := if S.toLeft.card = 1 then 0 else 1
  have up (S : Zone m k) : C S ≤ 1 := by unfold C; split <;> decide
  refine F.solve hm hk false (fun _ => True) C ?_ ?_ ?_
  · obtain ⟨b⟩ := ‹Nonempty ι›
    obtain ⟨y,w,hmw,hw,hp,hr,hc⟩ := start (F.cross_D hm b)
    exact ⟨y,w,hmw,hw,hr,trivial,by simpa [C,hp] using hc⟩
  · intro S h
    have := right_le S
    unfold W at h
    rw [show C S = 1 from ite_eq_right (by omega)]
  intro S hs hu hr _
  by_cases h : S.toLeft.card = 1
  · obtain ⟨b,j,hj,hg⟩ := (hr.single hm hf h).hits
    have := up (F.G b j S)
    exact hg.advance trivial (by omega)
  have h1 : C S = 1 := ite_eq_right h
  by_cases he : S.toLeft = ∅
  · obtain ⟨b,w,ha⟩ := F.restore he hr.pos
    obtain ⟨e,j,hj,hg⟩ := ha.lowCross (F.cross_D hm b)
    have hcost := low_cost false hs he
    simp at hcost
    have := ha.len he hr.pos
    have := up (F.G e j (F.pre (F.B b :: w) S))
    exact hg.recover ha.flat trivial (by omega)
  by_cases ht : S.toLeft = univ
  · have := high_cost false hr hu ht
    have := hr.pos
    obtain ⟨hl,hp,ht'⟩ := high_args hu ht
    obtain ⟨b,w,ha⟩ := F.restore hl hp
    obtain ⟨e,j,hj,hg⟩ := ha.highCross (high_early hm hf b)
    have := ha.faster (hd.resolve_right (by omega)) hl
    have := up (F.G e j (F.pre (F.B b :: w) S))
    exact hg.recover ha.highFlat trivial (by omega)
  obtain ⟨b,j,hj,hg⟩ := (hr.cross (left_pos he) (left_not_full ht)).hits
  have := up (F.G b j S)
  exact hg.advance trivial (by omega)

end Family

omit [NeZero m] in
/-- When the empty-side and full-side budgets fall on the same weight, they can be added together. -/
theorem overlap {t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hd : m+2 = 2*t) :
    k - t + 1 ≤ extra m k true (m+2) := by
  have hi : t-2 ∈ range (k-1) := mem_range.mpr (by omega)
  have h0 : 0 ∈ range (k-1) := mem_range.mpr (by omega)
  rw [extra,sum_add_distrib]
  apply Nat.add_le_add
  · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    simp [Nat.sub_add_cancel ht, hd]
  · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) h0)
    simp

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

/-- When the first increase from D is expensive, recover 1 step at the specified weight.
Fix the merging letter to b when this increase reaches the full side. -/
theorem solve_reserve (hm : 4 ≤ m) (hk : 2 ≤ k) (hf : ¬ F.Fast)
    (b : ι) (d : ℕ) (lo : 3 < d) (up : d < m+2*k) (pos : 1 ≤ extra m k true d)
    (low : ∀ S, W S = d → F.Ready S → S.toLeft = ∅ →
      ∀ w, F.first S w → w.length ≤ extra m k true d)
    (high : ∀ S, W S = d → (F.d b).tail ∈ S.toRight → S.toLeft = univ →
      ∀ w, F.first Sᶜ w → w.length ≤ S.toRight.card) : F.Solved := by
  let I (S : Zone m k) := S.toLeft.card = m → (F.d b).tail ∈ S.toRight
  let C (S : Zone m k) := (if S.toLeft.card = 0 then 1 else 0) + (if d < W S then 1 else 0)
  have hm3 : 3 ≤ m := by omega
  refine F.solve hm3 (by omega) true I C ?_ ?_ ?_
  · obtain ⟨y,w,hmw,hw,hp,hr,hc⟩ := start (F.cross_D hm3 b)
    exact ⟨y,w,hmw,hw,hr,fun h => by omega,by unfold C; rw [hp,hw]; simpa [show ¬d<3 by omega] using hc⟩
  · intro S h
    simp [C,h,up]
  intro S hs hu hr hi
  have changeCredit (T : Zone m k) (h : W T = W S + 1) (hp : T.toLeft.card ≠ 0) :
      C T ≤ (if W S = d then 1 else 0) + (if d < W S then 1 else 0) := by
    simp only [C,h,ite_eq_right hp,zero_add]; split_ifs <;> omega
  have time : (if W S = d then 1 else 0) ≤ extra m k true (W S) := by
    split
    · rename_i h; rw [h]; exact pos
    · exact Nat.zero_le _
  by_cases he : S.toLeft = ∅
  · obtain ⟨a,w,ha⟩ := F.restore he hr.pos
    obtain ⟨e,j,hj,hg⟩ := ha.lowCross (F.cross_D hm3 a)
    have hp := ha.lowCount
    have := hg.change
    have hT := changeCredit (F.G e j (F.pre (F.B a :: w) S))
      (hg.mass.trans (congrArg (· + 1) ha.weight)) (by omega)
    have hc : C S = 1 + (if d < W S then 1 else 0) := by simp [C,he]
    refine hg.recover ha.flat (fun h => by omega) ?_
    by_cases hd : W S = d
    · have := low S hd hr he _ ha
      rw [← hd] at this
      rw [ite_eq_left hd] at hT
      omega
    have := low_cost true hs he
    have := ha.len he hr.pos
    rw [ite_eq_right hd] at hT; omega
  have hpos := left_pos he
  have hc : C S = (if d < W S then 1 else 0) := by simp [C,he]
  by_cases ht : S.toLeft = univ
  · obtain ⟨hl,hp,ht'⟩ := high_args hu ht
    obtain ⟨a,w,ha⟩ := F.restore hl hp
    obtain ⟨e,j,hj,hg⟩ := ha.highCross (high_early hm3 hf a)
    have := ha.highCount
    have := hg.change
    have hT := changeCredit (F.G e j (F.pre (F.B a :: w) S))
      (hg.mass.trans (congrArg (· + 1) ha.highFlat.2)) (by omega)
    have hcost := high_cost true hr hu ht
    simp at hcost
    have := hr.pos
    refine hg.recover ha.highFlat (fun h => by omega) ?_
    by_cases hd : W S = d
    · have := high S hd (hi (full_cards ht)) ht _ ha
      rw [ite_eq_left hd] at hT; omega
    have := ha.len hl hp
    rw [ite_eq_right hd] at hT; omega
  have hp := left_not_full ht
  by_cases hh : S.toLeft.card + 1 = m
  · obtain ⟨j,hj,hg⟩ := F.pick b hh
    have := hg.change
    have := changeCredit _ hg.mass (by omega)
    exact hg.advance (fun _ => hg.tail) (by omega)
  by_cases h1 : S.toLeft.card = 1
  · obtain ⟨e,j,hj,hg⟩ := (hr.single hm3 hf h1).hits
    have := hg.change
    have hT : C (F.G e j S) ≤ 1 + (if W S = d then 1 else 0) +
        (if d < W S then 1 else 0) := by
      simp only [C,hg.mass]; split_ifs <;> omega
    exact hg.advance (fun h => by omega) (by omega)
  obtain ⟨e,j,hj,hg⟩ := (hr.cross hpos hp).hits
  have := hg.change
  have := changeCredit _ hg.mass (by omega)
  exact hg.advance (fun h => by omega) (by omega)

end Family

theorem two_eq {X : Type} [DecidableEq X] {U : Finset X} {x y z : X}
    (h : U.card ≤ 2) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  have hc := card_erase_of_mem hy
  exact card_le_one_iff.mp (show (U.erase y).card ≤ 1 by omega)
    (mem_erase.mpr ⟨hxy,hx⟩) (mem_erase.mpr ⟨hzy,hz⟩)

theorem two_iter {a : Equiv.Perm (Fin k)} {x : Fin k} {j : ℕ}
    (hk : k = 2) (h : a^[j] x ≠ x) : a^[j+1] x = x := by
  have hn : a x ≠ x := fun e => h (Function.iterate_fixed e j)
  have h2 : (univ : Finset (Fin k)).card ≤ 2 := by simp [hk]
  rw [Function.iterate_succ_apply']
  exact two_eq h2 (mem_univ _) (mem_univ _) (mem_univ _) (a.injective.ne h) hn.symm

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

/-- Case where there are only 2 outer points and all chains consist of the same single point.
Whether the rotation fixes that point determines where the short increase occurs. -/
theorem solve_two (hm : 4 ≤ m) (hk : k = 2) (hf : ¬F.Fast) (b : ι)
    (hd : ¬F.Different) (ht : ∀ i, (F.d i).tail = (F.d i).head) : F.Solved := by
  let h := (F.d b).head
  let C (S : Zone m k) := if S.toLeft.card = 1 then 0 else
    if S.toLeft.card = 0 ∧ F.a^[m-1] h ≠ h then 2 else 1
  have h3 : 3 ≤ m := by omega
  have one (S : Zone m k) (hp : S.toLeft.card = 1) : C S = 0 := ite_eq_left hp
  have up (S : Zone m k) (hp : S.toLeft.card ≠ 0) : C S ≤ 1 := by
    unfold C; split
    · decide
    · rw [ite_eq_right (fun h => hp h.1)]
  have reg (S : Zone m k) (hp : 2 ≤ S.toLeft.card) : C S = 1 := by
    unfold C; rw [ite_eq_right (by omega),ite_eq_right (fun h => by omega)]
  refine F.solve h3 (by omega) true (fun _ => True) C ?_ ?_ ?_
  · obtain ⟨y,w,hmw,hw,hp,hr,hc⟩ := start (F.cross_D h3 b)
    exact ⟨y,w,hmw,hw,hr,trivial,by rw [one _ hp,add_zero]; exact hc⟩
  · intro S hw
    have := right_le S
    unfold W at hw
    rw [reg S (by omega)]
  intro S hs hu hr _
  by_cases he : S.toLeft = ∅
  · have h0 := empty_card he
    have ha : F.first S [F.B b] := by
      have := right_le S
      unfold W at hs
      apply first.one _ he
      apply now
      rw [S.toRight.eq_univ_of_card (by rw [Fintype.card_fin]; omega)]
      exact mem_univ _
    obtain ⟨e,j,hj,hg⟩ := ha.lowCross (F.cross_D h3 b)
    have hl : j = m-1 := by
      by_contra hn
      have hh : F.CrossAt (F.pre [F.B b] S).toLeft (m-1) := ⟨e,j,by omega,hg⟩
      rw [ha.low] at hh
      exact hf ⟨b,hh⟩
    have hp := ha.lowCount
    have := hg.change
    have := up (F.G e j (F.pre [F.B b] S)) (by omega)
    refine hg.recover ha.flat trivial ?_
    by_cases hfix : F.a^[m-1] h = h
    · have hn : F.a^[j] (F.d e).head ∉ (F.pre [F.B b] S).toRight := by
        rw [hl, same hd e b, show (F.d b).head = h from rfl, hfix,
          F.B_right, ite_eq_left (ht b).symm, he]
        exact notMem_empty _
      have hp' := hg.count
      rw [ite_eq_right hn] at hp'
      have hc : C S = 1 := by unfold C; rw [h0]; simp [hfix]
      rw [one _ (by omega),List.length_singleton]; omega
    have hc : C S = 2 := by
      unfold C; rw [ite_eq_right (by omega),ite_eq_left ⟨h0,hfix⟩]
    rw [List.length_singleton]; omega
  have hp := left_pos he
  by_cases h1 : S.toLeft.card = 1
  · obtain ⟨e,j,hj,hg⟩ := (hr.single h3 hf h1).hits
    refine hg.advance trivial ?_
    by_cases hn : (F.G e j S).toLeft.card = 0 ∧ F.a^[m-1] h ≠ h
    · obtain ⟨i,hi,_⟩ := hr
      have hh : h ∈ S.toRight := by rw [ht i,same hd i b] at hi; exact hi
      have he' := hg.miss (by omega)
      rw [same hd e b] at he'
      have hfix : F.a^[j+1] h = h := two_iter hk (fun eq => he' (eq.symm ▸ hh))
      have hne : j+1 ≠ m-1 := fun eq => hn.2 (eq ▸ hfix)
      have hlim : C (F.G e j S) ≤ 2 := by unfold C; split_ifs <;> decide
      omega
    have hlim : C (F.G e j S) ≤ 1 := by
      unfold C; rw [ite_eq_right hn]; split <;> decide
    omega
  have hc := reg S (by omega)
  by_cases hu' : S.toLeft = univ
  · obtain ⟨hl,ht',he'⟩ := high_args hu hu'
    obtain ⟨i,w,ha⟩ := F.restore hl ht'
    obtain ⟨e,j,hj,hg⟩ := ha.highCross (high_early h3 hf i)
    have := ha.highCount
    have := hg.change
    have := up (F.G e j (F.pre (F.B i :: w) S)) (by omega)
    have := ha.len hl ht'
    have hcost := high_cost true hr hu hu'
    simp at hcost
    have := hr.pos
    exact hg.recover ha.highFlat trivial (by omega)
  obtain ⟨e,j,hj,hg⟩ := (hr.cross hp (left_not_full hu')).hits
  have := hg.change
  have := up (F.G e j S) (by omega)
  exact hg.advance trivial (by omega)

/-- Upper bound when the cycle size is at least 4 or there are distinct heads. -/
theorem solve_large [Nonempty ι] (hm : 3 ≤ m) (hk : 1 ≤ k)
    (hd : F.Different ∨ 4 ≤ m) : F.Solved := by
  by_cases hf : F.Fast
  · exact solve_fast hm hk hf hd
  by_cases h : F.Different ∨ k = 1
  · exact solve_different hm hk hf h
  have hdiff : ¬ F.Different := fun t => h (.inl t)
  have hm4 := hd.resolve_left hdiff
  have hk2 : 2 ≤ k := by have : k ≠ 1 := fun t => h (.inr t); omega
  by_cases ht : ∀ i, (F.d i).tail = (F.d i).head
  · obtain ⟨b⟩ := ‹Nonempty ι›
    by_cases h2 : k = 2
    · exact solve_two hm4 h2 hf b hdiff ht
    have he := low_extra (m := m) (t := 2) true le_rfl hk2
    change k - 2 + 0 ≤ extra m k true 4 at he
    refine solve_reserve hm4 hk2 hf b 4 (by omega) (by omega) (by omega) ?_ ?_
    · intro S _ hr _ w hw
      obtain ⟨i,hi,_⟩ := hr
      rw [ht i] at hi
      have := hw.2 _ (now (F := F) i hi)
      rw [List.length_singleton] at this; omega
    · intro S hs hr hu
      have := card_pos.mpr (show S.toRight.Nonempty from ⟨_,hr⟩)
      rw [W,full_cards hu] at hs; omega
  obtain ⟨b,hb⟩ := not_forall.mp ht
  have he := high_extra (m := m) (t := 1) true le_rfl hk2
  change 1 ≤ extra m k true (m+2) at he
  refine solve_reserve hm4 hk2 hf b (m+2) (by omega) (by omega) he ?_ ?_
  · intro S hs hr hl w hw
    rw [W,empty_card hl] at hs
    have := overlap (m := m) (t := S.toRight.card) (by omega) (right_le S) (by omega)
    have := hw.len hl hr.pos; omega
  · intro S hs hr hu w hw
    rw [W,full_cards hu] at hs
    have h0 : (F.d b).head ∈ Sᶜ.toRight := by
      rw [compl_right,mem_compl]
      exact fun t => hb (card_le_one_iff.mp (by omega) hr t)
    have := hw.2 _ (now (F := F) b h0)
    rw [List.length_singleton] at this; omega

end Family

/-! ## Reaching words along the chain -/

namespace Branch

variable (d : Branch m k)

def segment (i : ℕ) := (range i).image d.c
def outside := (d.segment d.L)ᶜ

omit [NeZero m] in
theorem size_segment {i : ℕ} (hi : i ≤ d.L) : (d.segment i).card = i := by
  unfold segment
  rw [card_image_of_injOn,card_range]
  intro x hx y hy
  exact d.inj x (lt_of_lt_of_le (mem_range.mp hx) hi) y (lt_of_lt_of_le (mem_range.mp hy) hi)

omit [NeZero m] in
theorem size_outside : d.outside.card = k - d.L := by
  rw [outside,card_compl,Fintype.card_fin,d.size_segment le_rfl]

omit [NeZero m] in
theorem tail_not {i : ℕ} (hi : i < d.L) : d.tail ∉ d.segment i := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have := mem_range.mp hj
  have := d.inj j (by omega) (d.L-1) (by omega) he
  omega

omit [NeZero m] in
theorem inside {i : ℕ} (hi : i < d.L) : d.c i ∉ d.outside :=
  fun h => mem_compl.mp h (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

omit [NeZero m] in
theorem head_in : d.head ∉ d.outside := d.inside d.pos

omit [NeZero m] in
theorem tail_in : d.tail ∉ d.outside := d.inside (by have := d.pos; omega)

omit [NeZero m] in
theorem step_out {z : Fin k} (hz : z ∈ d.outside) : d.next z ∈ d.outside := by
  apply mem_compl.mpr
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  cases i with
  | zero => exact d.tail_in (by rw [tail,d.next.injective (d.wrap.trans he)]; exact hz)
  | succ i =>
    have hi' := mem_range.mp hi
    exact d.inside (i := i) (by omega) ((d.next.injective ((d.shift i hi').trans he)).symm ▸ hz)

end Branch

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

theorem through_chain (F : Family α ι m k) (b : ι) {x : ZMod m} (hx : x ∈ (F.d b).D)
    (hj : j < (F.d b).L) :
    F.M.evalFrom (inl x) (List.replicate (j+1) (F.B b)) = inr ((F.d b).c j) := by
  induction j with
  | zero => simp [F.branch, Branch.step,hx,Branch.head]
  | succ j ih =>
    have hn : (F.d b).c j ≠ (F.d b).tail := by
      intro h
      have := (F.d b).inj j (by omega) ((F.d b).L-1) (by omega) h
      omega
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih (by omega), F.branch,
      Branch.step, ite_eq_right hn, (F.d b).shift _ hj]

theorem off_chain (F : Family α ι m k) (b : ι) (hj : j < (F.d b).L) :
    F.M.evalFrom (inr ((F.d b).c j)) (List.replicate ((F.d b).L-j) (F.B b)) =
      inl (F.d b).s := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F.d b).D.card by rw [Branch.D_card]; decide)
  have he : (F.d b).L-1 < (F.d b).L := by omega
  rw [← F.through_chain b hx hj, ← DFA.evalFrom_of_append, ← List.replicate_add,
    show j+1+((F.d b).L-j) = ((F.d b).L-1+1)+1 by omega,
    List.replicate_succ', DFA.evalFrom_append_singleton, F.through_chain _ hx he, F.branch,
    Branch.step, ite_eq_left (show (F.d b).c _ = (F.d b).tail from rfl)]

theorem touch_chain (F : Family α ι m k) (b : ι)
    (hj : j < (F.d b).L) (hc : (F.d b).c j ∈ S.toRight) :
    F.touch S (List.replicate (j+1) (F.B b)) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F.d b).D.card by rw [Branch.D_card]; decide)
  exact touch_iff.mpr ⟨x,by rw [F.through_chain b hx hj]; exact mem_toRight.mp hc⟩

theorem touch_tail (F : Family α ι m k) (b : ι) (ht : (F.d b).tail ∈ S.toRight) :
    F.touch S (List.replicate (F.d b).L (F.B b)) := by
  have := (F.d b).pos
  have h := F.touch_chain b (j := (F.d b).L-1) (by omega) ht
  rw [Nat.sub_add_cancel this] at h; exact h

theorem low_external (F : Family α ι m k) (b : ι)
    (hl : ∀ v, F.touch S v → (F.d b).L ≤ v.length) :
    S.toRight ⊆ insert (F.d b).tail (F.d b).outside := by
  intro z hz
  apply mem_insert.mpr
  by_cases he : z ∈ (F.d b).outside
  · exact .inr he
  rw [Branch.outside,mem_compl,not_not] at he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hi' := mem_range.mp hi
  have := hl _ (F.touch_chain b hi' hz)
  rw [List.length_replicate] at this
  left; rw [Branch.tail, show i = (F.d b).L-1 by omega]

theorem external_after (F : Family α ι m k) (b : ι)
    (hl : ∀ v, F.touch S v → (F.d b).L ≤ v.length) :
    (F.pre (List.replicate (F.d b).L (F.B b)) S).toRight ⊆ (F.d b).outside := by
  intro z hz
  apply mem_compl.mpr
  intro he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hi' := mem_range.mp hi
  have hm := mem_back.mp (mem_toRight.mp hz)
  rw [show List.replicate (F.d b).L (F.B b) =
      List.replicate ((F.d b).L-i) (F.B b) ++ List.replicate i (F.B b) by
        rw [← List.replicate_add, Nat.sub_add_cancel hi'.le],
      DFA.evalFrom_of_append, F.off_chain _ hi'] at hm
  have := hl _ (touch_iff.mpr ⟨_,hm⟩)
  rw [List.length_replicate] at this; omega

theorem high_soon (h : F.first Sᶜ w) (b : ι) (ht : (F.d b).tail ∈ S.toRight)
    (hl : S.toRight.card < (F.d b).L) : w.length ≤ S.toRight.card := by
  by_contra hn
  let U := (F.d b).segment S.toRight.card
  have hsub : U ⊆ S.toRight := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hi' := mem_range.mp hi
    by_contra he
    have h' := F.touch_chain (S := Sᶜ) b (j := i) (by omega) (by simpa [compl_right] using he)
    have := h.2 _ h'
    rw [List.length_replicate] at this; omega
  have hu : U = S.toRight := eq_of_subset_of_card_le hsub
    ((F.d b).size_segment hl.le).ge
  have := (F.d b).tail_not hl
  exact this (show (F.d b).tail ∈ U by rw [hu]; exact ht)

end Family

/-! ## Strong connectivity and maximum weight -/

theorem W_mass (S : Zone m k) : W S = mass (ringSet m k) S := by
  have he : ringSet m k ∩ S = S.toLeft.disjSum (∅ : Finset (Fin k)) := by
    ext q; cases q <;> simp
  have hw := mass_card (ringSet m k) S
  rw [he,card_disjSum,card_empty] at hw
  have := card_toLeft_add_card_toRight (u := S)
  unfold W; omega

namespace Family

variable {F : Family α ι m k} {S T : Zone m k} {b e : ι} {w : List α} {j : ℕ}

open CernyMass

/-- Consider the set of points unable to return to the cycle; its preimage always contains itself.
This contradicts weight preservation when the cycle first appears in the preimage. -/
theorem escape (F : Family α ι m k) (q : State m k) :
    ∃ (z : ZMod m) (w : List α), F.M.evalFrom q w = inl z := by
  classical
  by_contra hn
  let U : Zone m k := univ.filter fun x =>
    ¬ ∃ (z : ZMod m) (w : List α), F.M.evalFrom x w = inl z
  have mem (x : State m k) : x ∈ U ↔ ¬ ∃ (z : ZMod m) (w : List α),
      F.M.evalFrom x w = inl z := by simp [U]
  have hl : U.toLeft = ∅ := empty_left.mpr fun x hx => (mem _).mp hx ⟨x,[],rfl⟩
  have ht : 0 < U.toRight.card := by
    have hq := (mem q).mpr hn
    cases q with
    | inl x => exact (empty_left.mp hl _ hq).elim
    | inr z => exact card_pos.mpr ⟨z,mem_toRight.mpr hq⟩
  obtain ⟨b,w,hw⟩ := F.restore hl ht
  have sub : U.toRight ⊆ (F.pre (F.B b::w) U).toRight := by
    intro z hz
    apply mem_toRight.mpr
    apply mem_back.mpr
    apply (mem _).mpr
    rintro ⟨x,v,hx⟩
    exact (mem _).mp (mem_toRight.mp hz) ⟨x,(F.B b::w)++v, by rw [DFA.evalFrom_of_append]; exact hx⟩
  have := card_le_card sub
  have he := hw.weight
  rw [W,hw.lowCount,W,empty_card hl] at he; omega

theorem circulate (F : Family α ι m k) (x z : ZMod m) :
    ∃ j, F.M.evalFrom (inl x) (List.replicate j F.A) = inl z :=
  ⟨(z-x).val,by rw [spin_left,ZMod.natCast_zmod_val,add_sub_cancel]⟩

theorem connected (F : Family α ι m k) : Connected F.M := by
  intro q y
  obtain ⟨x,w,hw⟩ := F.escape q
  have inside (z : ZMod m) : ∃ v, F.M.evalFrom q v = inl z := by
    obtain ⟨j,hj⟩ := F.circulate x z
    exact ⟨w ++ List.replicate j F.A,by rw [DFA.evalFrom_of_append,hw,hj]⟩
  cases y with
  | inl z => exact inside z
  | inr z =>
    obtain ⟨s,u,hu⟩ := F.reach z
    obtain ⟨v,hv⟩ := inside s
    exact ⟨v++u,by rw [DFA.evalFrom_of_append,hv,hu]⟩

theorem hole (F : Family α ι m k) (b : ι) (q : State m k) :
    F.M.step q (F.B b) ≠ inl (F.d b).r := by
  rw [F.branch]
  cases q with
  | inl x =>
    rw [Branch.step]; split
    · exact Sum.inr_ne_inl
    · rename_i h
      exact fun he => h (mem_insert_of_mem (mem_singleton.mpr
        ((F.d b).base.eq_symm_apply.mpr (Sum.inl.inj he))))
  | inr z =>
    rw [Branch.step]; split
    · exact fun he => (F.d b).ne (Sum.inl.inj he)
    · exact Sum.inr_ne_inl

theorem rot_inj (F : Family α ι m k) : Function.Injective (transition F.M F.A) := by
  rintro (x | z) (y | t) h <;> simp [transition,F.rotate,spin] at h ⊢ <;> exact h

theorem exact_high (F : Family α ι m k) (t : α) (z : Fin k) :
    incoming (wt (ringSet m k)) (transition F.M t) (inr z) = 2 := by
  let S : Zone m k := {inr z}
  have hl : S.toLeft = ∅ := by ext; simp [S]
  have he : F.pre [t] S = fiber (transition F.M t) (inr z) := by
    ext; simp [pre,S,fiber,transition]
  have h := F.neutral t hl
  rw [W_mass,W_mass,he] at h
  simpa [mass,S,wt,incoming] using h

theorem good (F : Family α ι m k) : Good F.M (wt (ringSet m k)) := by
  refine ⟨fun x => by unfold wt; split <;> decide,?_⟩
  rintro t (x | z)
  · simpa only [wt,inl_ring,ite_true] using (le_max_left 1
      (incoming (wt (ringSet m k)) (transition F.M t) (inl x)))
  · rw [F.exact_high]; simp [wt]

/-- If the alphabet is finite, the iteratively computed maximum weight is indeed this two-layer weight. -/
theorem canonical [Fintype α] [Nonempty ι] (F : Family α ι m k) :
    CernyMass.canonical F.M = wt (ringSet m k) := by
  obtain ⟨b⟩ := ‹Nonempty ι›
  refine CernyMass.TwoLayers.canonical_eq F.good F.connected
    (fun x => by unfold wt; split <;> decide) ?_ (F.hole b) F.rot_inj ?_
  · rintro t (x | z) hz
    · simp [wt] at hz
    · exact F.exact_high t z
  · rintro (x | z) hz
    · exact F.circulate _ _
    · simp [wt] at hz

end Family

end General

/-! ## Cycle of size 3 with a common head -/

/-- For a cycle of size 3, fix the merging letter and use only two rotation counts. -/
structure Schedule (F : Family α ι 3 k) where
  b : ι
  e : ℕ
  o : ℕ
  shared : ¬ F.Different
  ep : e < 3
  op : o < 3
  ne : e ≠ o
  even : (F.d b).s + (e : ZMod 3) ∈ (F.d b).D ∧
    (F.d b).r + (e : ZMod 3) ∉ (F.d b).D
  odd : (F.d b).s + (o : ZMod 3) ∈ univ \ (F.d b).D ∧
    (F.d b).r + (o : ZMod 3) ∉ univ \ (F.d b).D

namespace Schedule

variable {F : Family α ι 3 k} {R : Schedule F} {S T : Zone 3 k} {i j : ℕ} {w : List α}

abbrev d (R : Schedule F) := F.d R.b

theorem exists_of_shared (hd : ¬ F.Different) (b : ι) : Nonempty (Schedule F) := by
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (univ \ (F.d b).D).card = 1 from high_card _)
  let e := (q - (F.d b).r).val
  let o := (q - (F.d b).s).val
  have er : (F.d b).r + (e : ZMod 3) = q := by rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have os : (F.d b).s + (o : ZMod 3) = q := by rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have ne := (F.d b).ne
  have out (x : ZMod 3) : x ∉ (F.d b).D ↔ x = q := by
    rw [← mem_singleton, ← hq]; simp
  refine ⟨⟨b,e,o,hd,ZMod.val_lt _,ZMod.val_lt _,?_,?_,?_⟩⟩
  · intro h; rw [h] at er; exact ne (add_right_cancel (os.trans er.symm))
  · exact ⟨by_contradiction fun h => ne (add_right_cancel (((out _).mp h).trans er.symm)),
      (out _).mpr er⟩
  · rw [hq]; exact ⟨mem_singleton.mpr os,
      fun h => ne (add_right_cancel (os.trans (mem_singleton.mp h).symm))⟩

theorem aligned_one (d : Branch 3 k) {P : Finset (ZMod 3)}
    (ha : Aligned d.D P) (hp : P.card = 1) : P = univ \ d.D := by
  obtain ⟨q,rfl⟩ := card_eq_one.mp hp
  exact eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,single_out _ ha⟩))
    (by rw [high_card,card_singleton])

theorem aligned_two (d : Branch 3 k) {P : Finset (ZMod 3)}
    (ha : Aligned d.D P) (hp : P.card = 2) : P = d.D := by
  have hc : Pᶜ.card = 1 := by rw [card_compl,ZMod.card,hp]
  have h := aligned_one d (P := Pᶜ) (fun x hx y hy => by simp [ha x hx y hy]) hc
  exact compl_injective (h.trans (by ext; simp))

/-- Invariant maintained immediately after an increase. -/
structure Good (R : Schedule F) (S : Zone 3 k) (n : ℕ) : Prop where
  weight : W S = n
  tail : R.d.tail ∈ S.toRight
  agree : Aligned R.d.D S.toLeft

theorem Good.pos (h : R.Good S j) : 0 < S.toRight.card := card_pos.mpr ⟨_,h.tail⟩

theorem Good.odd (h : R.Good S (2*i+3)) :
    (S.toLeft = univ \ R.d.D ∧ S.toRight.card = i+1) ∨
    (S.toLeft = univ ∧ S.toRight.card = i) := by
  have hw := h.weight
  have := left_le S
  unfold W at hw
  by_cases hp : S.toLeft.card = 1
  · exact .inl ⟨aligned_one _ h.agree hp,by omega⟩
  exact .inr ⟨S.toLeft.eq_univ_of_card (by rw [ZMod.card]; omega),by omega⟩

theorem Good.even (h : R.Good S (2*i+4)) :
    (S.toLeft = R.d.D ∧ S.toRight.card = i+1) ∨
    (S.toLeft = ∅ ∧ S.toRight.card = i+2) := by
  have hw := h.weight
  have := left_le S
  unfold W at hw
  by_cases hp : S.toLeft.card = 2
  · exact .inl ⟨aligned_two _ h.agree hp,by omega⟩
  exact .inr ⟨card_eq_zero.mp (by omega),by omega⟩

theorem gain_good (R : Schedule F) (h : F.Hits R.b i S) (hw : W S = j) :
    R.Good (F.G R.b i S) (j+1) := by
  refine ⟨h.mass.trans (congrArg (· + 1) hw),h.tail,?_⟩
  intro x hx y hy
  simp [Family.G, Family.pre, Family.gain, F.branch, Branch.step, hx, hy]

theorem even_hits (R : Schedule F) (hp : S.toLeft = R.d.D) : F.Hits R.b R.e S := by
  rw [Family.Hits,hp]; exact R.even

theorem odd_hits (R : Schedule F) (hp : S.toLeft = univ \ R.d.D) : F.Hits R.b R.o S := by
  rw [Family.Hits,hp]; exact R.odd

def H (R : Schedule F) (i : ℕ) := if i < R.d.L then i else i+1
def E (R : Schedule F) (i : ℕ) := min (k - (i+1)) R.d.L

theorem Good.prepare_odd (h : R.Good S (2*i+3)) (hi : i < k) :
    ∃ w, F.Flat w S ∧ (F.pre w S).toLeft = univ \ R.d.D ∧ w.length ≤ R.H i := by
  rcases h.odd with ⟨hp,_⟩ | ⟨hp,ht⟩
  · exact ⟨[],F.flat_nil S,by rw [show F.pre [] S = S by ext; simp [Family.pre],hp],Nat.zero_le _⟩
  obtain ⟨hl,hc,hn⟩ := Family.high_args (by rw [h.weight]; omega) hp
  obtain ⟨w,hw⟩ := Family.restore_as R.shared R.b hl hc
  refine ⟨_,hw.highFlat,hw.high,?_⟩
  unfold H; split
  · exact ht ▸ Family.high_soon hw R.b h.tail (by change S.toRight.card < R.d.L; omega)
  have := hw.len hl hc; omega

theorem Good.prepare_even (h : R.Good S (2*i+4)) :
    ∃ w, F.Flat w S ∧ (F.pre w S).toLeft = R.d.D ∧ w.length ≤ R.E i := by
  rcases h.even with ⟨hp,_⟩ | ⟨hp,ht⟩
  · exact ⟨[],F.flat_nil S,by rw [show F.pre [] S = S by ext; simp [Family.pre],hp],Nat.zero_le _⟩
  obtain ⟨w,hw⟩ := Family.restore_as R.shared R.b hp h.pos
  refine ⟨_,hw.flat,hw.low,le_min ?_ ?_⟩
  · have := hw.len hp h.pos; omega
  · have := hw.2 _ (F.touch_tail R.b h.tail)
    rw [List.length_replicate] at this; exact this

def oddCost (R : Schedule F) (i : ℕ) := R.H i + (R.o+1)
def evenCost (R : Schedule F) (i : ℕ) := R.E i + (R.e+1)
def total (R : Schedule F) (i : ℕ) :=
  ∑ j ∈ Ico i k, (R.oddCost j + R.evenCost j)

theorem total_next (R : Schedule F) (hi : i < k) :
    R.total i = R.oddCost i + R.evenCost i + R.total (i+1) := by
  rw [total, sum_eq_sum_Ico_succ_bot hi]; rfl

theorem total_end (R : Schedule F) : R.total k = 0 := by simp [total]

/-- Savings in the first two pairs and the cumulative length budget per pair. -/
def amount (R : Schedule F) (i : ℕ) :=
  i*(k+4) + (i - R.d.L) +
    (if i = 0 then (k - R.d.L - 1) + (if R.e + R.o ≤ 2 then 1 else 0) else 0) +
    (if i ≤ 1 then k - R.d.L - 2 else 0)

theorem amount_next (R : Schedule F) (hi : i < k) :
    R.amount i + (R.oddCost i + R.evenCost i) ≤ R.amount (i+1) := by
  have := R.ep
  have := R.op
  have := R.ne
  have := R.d.pos
  have := R.d.le
  unfold amount oddCost evenCost H E
  rw [Nat.add_mul,one_mul]
  by_cases h0 : i = 0
  · subst i
    simp only [zero_mul, zero_add, Nat.zero_le,
      Nat.zero_sub, Nat.le_refl, ite_true, Nat.succ_ne_zero, ite_false]
    split_ifs <;> omega
  by_cases h1 : i = 1
  · subst i
    simp only [one_mul, Nat.le_refl, ite_true, Nat.succ_ne_zero, ite_false,
      show ¬1+1 ≤ 1 by decide]
    split_ifs <;> omega
  rw [ite_eq_right h0, ite_eq_right (show ¬i≤1 by omega),
    ite_eq_right (show i+1 ≠ 0 by omega), ite_eq_right (show ¬i+1 ≤ 1 by omega)]
  split_ifs <;> omega

theorem total_bound (R : Schedule F) (hi : i ≤ k) :
    R.amount i + R.total i ≤ R.amount k := by
  induction hi using Nat.decreasingInduction with
  | self => rw [R.total_end,add_zero]
  | of_succ i hi ih =>
    have := R.amount_next hi
    rw [R.total_next hi]; omega

theorem critical_numbers (R : Schedule F) (hex : (3+k-1)^2 < R.e+2+R.total 0) :
    R.e = 2 ∧ R.o = 1 ∧ (k - R.d.L = 1 ∨ k - R.d.L = 2) ∧
    R.e+2+R.total 0 = (3+k-1)^2+1 := by
  have := R.d.pos
  have := R.d.le
  have := R.ep
  have := R.op
  have := R.ne
  have he : (3+k-1)^2 = k*(k+4)+4 := by
    rw [show 3+k-1 = k+2 by omega]; ring
  have hu : R.amount k = k*(k+4)+(k-R.d.L) := by
    unfold amount
    rw [ite_eq_right (show k ≠ 0 by omega)]
    split <;> omega
  have hs := R.total_bound (Nat.zero_le k)
  rw [hu,amount,zero_mul] at hs
  simp only [Nat.zero_sub, Nat.zero_le, ite_true, zero_add] at hs
  split at hs <;> omega

def Finish (F : Family α ι 3 k) (S : Zone 3 k) (l : ℕ) :=
  ∃ w, F.Rises w S ∧ W (F.pre w S) = 3+2*k ∧ w.length ≤ l

def Need (F : Family α ι 3 k) (S : Zone 3 k) (l : ℕ) :=
  ∀ w, F.Rises w S → W (F.pre w S) = 3+2*k → l ≤ w.length

theorem Need.push {l : ℕ} (h : Need F S l) (w : List α) (hw : F.Rises w S) {t : ℕ} (hn : l = w.length+t) :
    Need F (F.pre w S) t := by
  intro u hr hu
  have hd := h (u++w) (hr.append hw) (by rw [F.pre_append]; exact hu)
  rw [List.length_append] at hd; omega

theorem Need.lower {l t : ℕ} (h : Need F S l) (v : List α) (hv : F.Rises v S) (hf : Finish F (F.pre v S) t) :
    l ≤ v.length+t := by
  obtain ⟨w,hr,hw,hc⟩ := hf
  have hd := h (w++v) (hr.append hv) (by rw [F.pre_append]; exact hw)
  rw [List.length_append] at hd; omega

theorem Finish.pull {l t : ℕ} (v : List α) (hv : F.Rises v S) (hf : Finish F (F.pre v S) t)
    (hn : v.length+t ≤ l) : Finish F S l := by
  obtain ⟨w,hr,hw,hc⟩ := hf
  exact ⟨w++v,hr.append hv,by rw [F.pre_append]; exact hw,by rw [List.length_append]; omega⟩

theorem Good.climb_odd (h : R.Good S (2*i+3)) (hi : i < k) :
    ∃ w, F.Rises w S ∧ R.Good (F.pre w S) (2*i+4) ∧ w.length ≤ R.oddCost i := by
  obtain ⟨v,hv,hp,hc⟩ := h.prepare_odd hi
  refine ⟨F.gain R.b R.o ++ v,(R.odd_hits hp).rises.append hv.1,?_,?_⟩
  · rw [F.pre_append]
    exact R.gain_good (R.odd_hits hp) (hv.2.trans h.weight)
  rw [List.length_append,Family.gain_length,oddCost]; omega

theorem Good.climb_even (h : R.Good S (2*i+4)) :
    ∃ w, F.Rises w S ∧ R.Good (F.pre w S) (2*(i+1)+3) ∧ w.length ≤ R.evenCost i := by
  obtain ⟨v,hv,hp,hc⟩ := h.prepare_even
  refine ⟨F.gain R.b R.e ++ v,(R.even_hits hp).rises.append hv.1,?_,?_⟩
  · rw [F.pre_append,show 2*(i+1)+3 = 2*i+4+1 by omega]
    exact R.gain_good (R.even_hits hp) (hv.2.trans h.weight)
  rw [List.length_append,Family.gain_length,evenCost]; omega

theorem Good.finish (h : R.Good S (2*i+3)) (hi : i ≤ k) : Finish F S (R.total i) := by
  induction hi using Nat.decreasingInduction generalizing S with
  | self =>
    exact ⟨[],(F.flat_nil _).1,by rw [show F.pre [] S = S by ext; simp [Family.pre],h.weight,add_comm],
      Nat.zero_le _⟩
  | of_succ i hi ih =>
    obtain ⟨v,hr,hv,hc⟩ := h.climb_odd hi
    obtain ⟨u,hr',hu,hl⟩ := hv.climb_even
    rw [R.total_next hi]
    exact Finish.pull (t := R.total (i+1)) (u++v) (hr'.append hr) (by rw [F.pre_append]; exact ih hu)
      (by rw [List.length_append]; omega)

theorem Good.finish_even (h : R.Good S (2*i+4)) (hi : i < k) :
    Finish F S (R.evenCost i + R.total (i+1)) := by
  obtain ⟨v,hr,hv,hc⟩ := h.climb_even
  exact Finish.pull v hr (hv.finish hi) (by omega)

/-- Odd and even stages when the lower bound matches the constructed cost. -/
structure Odd (R : Schedule F) (S : Zone 3 k) (i : ℕ) : Prop extends R.Good S (2*i+3) where
  need : Need F S (R.total i)

structure Even (R : Schedule F) (S : Zone 3 k) (i : ℕ) : Prop extends R.Good S (2*i+4) where
  need : Need F S (R.evenCost i + R.total (i+1))

theorem Odd.force (h : R.Odd S i) (hi : i < k)
    (hw : F.Flat w S) (hp : (F.pre w S).toLeft = univ \ R.d.D) :
    R.H i ≤ w.length := by
  have hg := R.gain_good (R.odd_hits hp) (hw.2.trans h.weight)
  have hf : Finish F (F.pre (F.gain R.b R.o ++ w) S) (R.evenCost i + R.total (i+1)) := by
    rw [F.pre_append]; exact hg.finish_even hi
  have hn := h.need.lower _ ((R.odd_hits hp).rises.append hw.1) hf
  rw [R.total_next hi,oddCost,List.length_append,Family.gain_length] at hn; omega

theorem Even.force (h : R.Even S i) (hi : i < k)
    (hw : F.Flat w S) (hp : (F.pre w S).toLeft = R.d.D) :
    R.E i ≤ w.length := by
  have hg := R.gain_good (R.even_hits hp) (hw.2.trans h.weight)
  rw [show 2*i+4+1 = 2*(i+1)+3 by omega] at hg
  have hf : Finish F (F.pre (F.gain R.b R.e ++ w) S) (R.total (i+1)) := by
    rw [F.pre_append]; exact hg.finish hi
  have hn := h.need.lower _ ((R.even_hits hp).rises.append hw.1) hf
  rw [evenCost,List.length_append,Family.gain_length] at hn; omega

theorem Odd.next (h : R.Odd S i) (hi : i < k)
    (hw : F.Flat w S) (hp : (F.pre w S).toLeft = univ \ R.d.D)
    (hc : w.length = R.H i) : R.Even (F.G R.b R.o (F.pre w S)) i := by
  refine ⟨R.gain_good (R.odd_hits hp) (hw.2.trans h.weight),?_⟩
  have hn := h.need.push (F.gain R.b R.o ++ w) ((R.odd_hits hp).rises.append hw.1)
    (t := R.evenCost i + R.total (i+1))
    (by rw [R.total_next hi,oddCost,List.length_append,Family.gain_length,hc]; omega)
  rw [F.pre_append] at hn; exact hn

theorem Even.next (h : R.Even S i)
    (hw : F.Flat w S) (hp : (F.pre w S).toLeft = R.d.D)
    (hc : w.length = R.E i) : R.Odd (F.G R.b R.e (F.pre w S)) (i+1) := by
  have hg := R.gain_good (R.even_hits hp) (hw.2.trans h.weight)
  rw [show 2*i+4+1 = 2*(i+1)+3 by omega] at hg
  have hn := h.need.push (F.gain R.b R.e ++ w) ((R.even_hits hp).rises.append hw.1)
    (t := R.total (i+1))
    (by rw [evenCost,List.length_append,Family.gain_length,hc]; omega)
  rw [F.pre_append] at hn; exact ⟨hg,hn⟩

theorem Odd.high (h : R.Odd S i) (hi : i < k) (hp : 0 < i) :
    S.toLeft = univ ∧ S.toRight.card = i ∧ (∀ v, F.touch Sᶜ v → R.H i ≤ v.length) := by
  rcases h.odd with ⟨hl,_⟩ | ⟨hl,ht⟩
  · have he : F.pre [] S = S := by ext; simp [Family.pre]
    have := h.force hi (F.flat_nil S) (by rw [he,hl])
    rw [List.length_nil,H] at this; split at this <;> omega
  obtain ⟨ha,hb,_⟩ := Family.high_args (by rw [h.weight]; omega) hl
  obtain ⟨w,hw⟩ := Family.restore_as R.shared R.b ha hb
  exact ⟨hl,ht,fun v hv => (h.force hi hw.highFlat hw.high).trans (hw.2 v hv)⟩

theorem Even.low (h : R.Even S i) (hi : i+1 < k) :
    S.toLeft = ∅ ∧ S.toRight.card = i+2 ∧ (∀ v, F.touch S v → R.E i ≤ v.length) := by
  rcases h.even with ⟨hl,_⟩ | ⟨hl,ht⟩
  · have he : F.pre [] S = S := by ext; simp [Family.pre]
    have hmin := h.force (by omega) (F.flat_nil S) (by rw [he,hl])
    have := R.d.pos
    rw [List.length_nil,E] at hmin; omega
  obtain ⟨w,hw⟩ := Family.restore_as R.shared R.b hl h.pos
  exact ⟨hl,ht,fun v hv => (h.force (by omega) hw.flat hw.low).trans (hw.2 v hv)⟩

/-! ## Case where every increase hits its length ceiling -/

/-- If the upper bound is exceeded, there is already no slack from the very first stage. -/
structure Tight (R : Schedule F) : Prop where
  even : R.e = 2
  odd : R.o = 1
  count : k - R.d.L = 1 ∨ k - R.d.L = 2
  start : ∃ S, R.Odd S 0

theorem tight (R : Schedule F) (h : ¬ F.Solved) : R.Tight := by
  let y : State 3 k := inr R.d.head
  let w := F.gain R.b R.e ++ [F.B R.b]
  let S := F.pre w {y}
  have hw : w.length = R.e+2 := by simp [w]
  have hg : R.Good S (2*0+3) := by
    obtain ⟨hp,_,ht⟩ := F.seed R.b
    unfold S w
    rw [F.pre_append]
    exact R.gain_good (R.even_hits hp) ht
  have hr : F.Rises w {y} := by
    have hp := (F.seed R.b).1
    exact (R.even_hits hp).rises.append (F.seed_rises R.b)
  have hs (v : List α) (hmv : F.Rises v S) (hv : W (F.pre v S) = 3+2*k) : (3+k-1)^2 < R.e+2+v.length := by
    have hm : W (F.pre (v++w) {y}) = 3+2*k := by rw [F.pre_append]; exact hv
    by_contra ha
    exact h (Family.solved_of_top hm (by rw [List.length_append,hw]; omega) (hmv.append hr))
  obtain ⟨u,hmu,hu,hc⟩ := hg.finish (Nat.zero_le k)
  obtain ⟨he,ho,hb,hx⟩ := R.critical_numbers
    (lt_of_lt_of_le (hs _ hmu hu) (Nat.add_le_add_left hc _))
  exact ⟨he,ho,hb,S,hg,fun v hmv hv => by have := hs _ hmv hv; omega⟩

theorem Tight.two (h : R.Tight) : 2 ≤ k := by
  have := h.count; have := R.d.pos; omega

theorem Tight.E0 (h : R.Tight) : R.E 0 = R.d.L := by
  have := h.count
  unfold E; omega

theorem Tight.source (h : R.Tight) :
    ∃ S, R.Even S 0 ∧ ∀ z ∈ S.toRight, z ≠ R.d.tail → F.a (R.d.next z) = R.d.tail := by
  obtain ⟨S,hs⟩ := h.start
  have hp := hs.pos
  obtain ⟨hl,ht⟩ := hs.odd.resolve_right (by rintro ⟨_,hc⟩; omega)
  have he : F.pre [] S = S := by ext; simp [Family.pre]
  have hc : ([] : List α).length = R.H 0 := by
    unfold H; rw [ite_eq_left (show 0 < R.d.L from R.d.pos)]; rfl
  have hv := hs.next (by have := h.two; omega) (F.flat_nil S) (by rw [he,hl]) hc
  rw [he,h.odd] at hv
  refine ⟨_,hv,?_⟩
  intro z hz hn
  rw [F.G_right,ite_eq_right hn,Function.iterate_one] at hz
  exact card_le_one_iff.mp ht.le hz hs.tail

theorem walk (R : Schedule F) (j : ℕ) (h : F.a^[j] R.d.head ∈ S.toRight) :
    F.touch S (F.gain R.b j) := by
  apply Family.of_head
  simpa [Family.pre,F.spin_right] using h

theorem Even.far (h : R.Even S i) (hk : k = R.d.L + (i+1)) :
    ∀ j : ℕ, F.a^[j] R.d.head ∈ R.d.outside → R.d.L ≤ j+1 := by
  have := R.d.pos
  obtain ⟨_,ht,hl⟩ := h.low (by omega)
  rw [show R.E i = R.d.L by unfold E; omega] at hl
  have hsub := F.low_external R.b hl
  have he : S.toRight = insert R.d.tail R.d.outside :=
    eq_of_subset_of_card_le hsub (by
      rw [card_insert_of_notMem R.d.tail_in,R.d.size_outside]; omega)
  intro j hj
  have hw := hl _ (R.walk (S := S) j (by rw [he]; exact mem_insert_of_mem hj))
  rw [Family.gain_length] at hw; exact hw

abbrev x (R : Schedule F) := F.a R.d.head
abbrev y (R : Schedule F) := F.a R.x

/-- The shortest return from weight 4 to 5 traverses the entire chain.
This forces the point reached after two rotations to lie outside the chain. -/
theorem Tight.middle (h : R.Tight) :
    (∃ S, R.Odd S 1) ∧ R.y ∈ R.d.outside ∧ (R.d.L = 1 → F.a R.y = R.d.head) := by
  obtain ⟨S,hs,hz⟩ := h.source
  have hk := h.two
  obtain ⟨_,_,hl⟩ := hs.low (by omega)
  rw [h.E0] at hl
  let w := List.replicate R.d.L (F.B R.b)
  have hw : F.first S w := ⟨F.touch_tail R.b hs.tail,fun v hv => by
    rw [show w.length = R.d.L from List.length_replicate]; exact hl v hv⟩
  have hp : (F.pre w S).toLeft = R.d.D := by
    have he : w = F.B R.b :: List.replicate (R.d.L-1) (F.B R.b) := by
      rw [← List.replicate_succ, Nat.sub_add_cancel R.d.pos]
    rw [he] at hw ⊢; exact hw.low
  have hg := hs.next hw.flat hp (by rw [h.E0]; exact List.length_replicate)
  obtain ⟨hu,_,_⟩ := hg.high (by omega) (by decide)
  have hh := (R.even_hits hp).include (by rw [full_cards hu,hp,Branch.D_card])
  rw [h.even] at hh
  have hy : R.y ∈ R.d.outside := F.external_after R.b hl hh
  refine ⟨⟨_,hg⟩,hy,?_⟩
  intro h1
  have hend := R.d.ends.mpr h1
  have ht : R.d.next R.y ∈ R.d.outside := R.d.step_out hy
  have hn : R.y ≠ R.d.tail := fun he => R.d.tail_in (he ▸ hy)
  have hn' : R.d.next R.y ≠ R.d.tail := fun he => R.d.tail_in (he ▸ ht)
  have eq : R.d.next (R.d.next R.y) = R.y := by
    by_cases he : R.d.next R.y = R.y
    · rw [he,he]
    have hc := R.d.size_outside
    have := h.count
    exact two_eq (by omega : R.d.outside.card ≤ 2) (R.d.step_out ht) ht hy
      (R.d.next.injective.ne he) (Ne.symm he)
  change R.y ∈ (F.pre (List.replicate R.d.L (F.B R.b)) S).toRight at hh
  rw [h1,List.replicate_one,F.B_right,ite_eq_right hn] at hh
  have := hz _ hh hn'
  rw [eq,hend] at this; exact this

theorem Tight.x_ne (h : R.Tight) : R.x ≠ R.d.head := by
  intro he
  have hyy : R.y = R.d.head := by rw [y,he]; exact he
  exact R.d.head_in (hyy ▸ h.middle.2.1)

theorem Tight.xy_ne (h : R.Tight) : R.x ≠ R.y := F.a.injective.ne h.x_ne.symm

theorem Tight.fifth (h : R.Tight) :
    ∃ S, R.Odd S 1 ∧ S.toLeft = univ ∧ S.toRight.card = 1 ∧
      ∀ v, F.touch Sᶜ v → R.H 1 ≤ v.length := by
  obtain ⟨S,hs⟩ := h.middle.1
  exact ⟨S,hs,hs.high h.two (by decide)⟩

theorem Tight.sixth (h : R.Tight) (hk : 3 ≤ k) (j : ℕ) (hj : j+1 = R.H 1)
    (hy : F.a^[j] R.d.head ≠ R.d.tail) :
    ∃ T, R.Even (F.G R.b 1 T) 1 ∧ R.x ∉ T.toRight ∧
      ∀ z, z ∈ T.toRight ↔ z = R.d.tail ∨ F.a^[j] (R.d.next z) = R.d.tail := by
  obtain ⟨S,hs,hu,ht,hl⟩ := h.fifth
  have hall (x : Fin k) : x ∈ S.toRight ↔ x = R.d.tail :=
    ⟨fun hx => card_le_one_iff.mp ht.le hx hs.tail, fun he => he.symm ▸ hs.tail⟩
  have ha : F.first Sᶜ (F.gain R.b j) := by
    refine ⟨R.walk _ ?_, fun v hv => ?_⟩
    · rw [compl_right,mem_compl,hall]; exact hy
    · rw [Family.gain_length,hj]; exact hl v hv
  have hp : (F.pre (F.gain R.b j) S).toLeft = univ \ R.d.D := ha.high
  have hg := hs.next (by omega) ha.highFlat hp (by rw [Family.gain_length,hj])
  obtain ⟨he,_,_⟩ := hg.low hk
  have hh := (R.odd_hits hp).miss (by rw [he,card_empty,hp,high_card])
  rw [h.odd] at hg hh
  refine ⟨_,hg,hh,?_⟩
  intro z
  change z ∈ (F.G R.b j S).toRight ↔ _
  rw [Family.G_right,hu]
  by_cases hz : z = R.d.tail
  · rw [ite_eq_left hz]; exact iff_of_true (mem_univ _) (.inl hz)
  · rw [ite_eq_right hz,hall,or_iff_right hz]

theorem Tight.far (h : R.Tight) {T : Zone 3 k} (hs : R.Even T 1) (j : ℕ)
    (hj : F.a^[j] R.d.head ∈ R.d.outside) : R.d.L ≤ j+1 := by
  have := R.d.le
  rcases h.count with hc | hc
  · obtain ⟨S,hS,_⟩ := h.source
    exact hS.far (by omega) j hj
  exact hs.far (by omega) j hj

theorem external_in_three (d : Branch 3 k) {z : Fin k} (hl : d.L ≤ 3)
    (h : z ≠ d.head) (hu : z ≠ d.tail) (hv : d.next z ≠ d.tail) :
    z ∈ d.outside := by
  apply mem_compl.mpr
  intro he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have := mem_range.mp hi
  have h0 : i ≠ 0 := fun eq => h (congrArg d.c eq)
  have h1 : i ≠ d.L-1 := fun eq => hu (congrArg d.c eq)
  exact hv ((d.shift i (by omega)).trans (congrArg d.c (by omega)))

theorem Tight.outside_size (h : R.Tight) (hx : R.x ∈ R.d.outside) :
    R.d.outside.card = 2 ∧ k = R.d.L + 2 := by
  have he := R.d.size_outside
  have := h.count
  have hn : ¬ R.d.outside.card ≤ 1 := fun h1 =>
    h.xy_ne (card_le_one_iff.mp h1 hx h.middle.2.1)
  omega

/-- For L ≥ 2, the return at weight 6 is shorter than scheduled. -/
theorem Tight.long (h : R.Tight) (hl : 2 ≤ R.d.L) : False := by
  have hk : 3 ≤ k := by have := h.count; omega
  have hn : R.d.head ≠ R.d.tail := fun he => by
    have := R.d.ends.mp he.symm; omega
  obtain ⟨T,hs,hx,ht⟩ := h.sixth hk 0 (by unfold H; split <;> omega) hn
  have hy := h.middle.2.1
  have h3 : R.d.L ≤ 3 := h.far hs 2 hy
  have hu : R.x ≠ R.d.tail := fun he => hx ((ht _).mpr (.inl he))
  have hv : R.d.next R.x ≠ R.d.tail := fun he => hx ((ht _).mpr (.inr he))
  have hz := external_in_three _ h3 h.x_ne hu hv
  have h2 : R.d.L = 2 := by have := h.far hs 1 hz; omega
  obtain ⟨hc,hk'⟩ := h.outside_size hz
  have hstep : R.d.next R.d.head = R.d.tail := by
    rw [Branch.head,R.d.shift _ (by omega),Branch.tail,h2]
  have ha : F.a R.d.tail ∉ R.d.outside := by
    intro he
    exact h.xy_ne (two_eq hc.le hz he hy (F.a.injective.ne hn) (F.a.injective.ne hu))
  rw [Branch.outside,mem_compl,not_not] at ha
  obtain ⟨i,hi,hi'⟩ := mem_image.mp ha
  have he : F.a R.d.tail ∈ T.toRight := by
    apply (ht _).mpr
    have := mem_range.mp hi
    rcases (show i = 0 ∨ i = R.d.L-1 by omega) with he | he
    · right; rw [← hi',he]; exact hstep
    · left; rw [← hi',he]; rfl
  have hhead : R.d.head ∈ (F.G R.b 1 T).toRight := by
    rw [F.G_right,ite_eq_right hn,Function.iterate_one]
    change F.a (R.d.next R.d.head) ∈ T.toRight
    rw [hstep]; exact he
  have hh := (hs.low hk).2.2 _ (Family.now (F := F) R.b hhead)
  rw [List.length_singleton,E] at hh; omega

/-- For L = 1, the return at weight 7 is shorter than scheduled. -/
theorem Tight.short (h : R.Tight) (hl : R.d.L = 1) : False := by
  have hend := R.d.ends.mpr hl
  have hx : R.x ∈ R.d.outside := by
    apply mem_compl.mpr
    intro he
    obtain ⟨i,hi,hi'⟩ := mem_image.mp he
    have := mem_range.mp hi
    rw [show i = 0 by omega] at hi'
    exact h.x_ne hi'.symm
  obtain ⟨hc,hk'⟩ := h.outside_size hx
  have hk : k = 3 := by omega
  have hu : R.x ≠ R.d.tail := fun he => h.x_ne (he.trans hend)
  obtain ⟨T,hs,hn,ht⟩ := h.sixth hk.ge 1 (by unfold H; split <;> omega) hu
  have ha := h.middle.2.2 hl
  have hfix : R.d.next R.x = R.x := by
    have hy : R.d.next R.x ≠ R.y := fun he =>
      hn ((ht _).mpr (.inr (by rw [he,Function.iterate_one,ha,hend])))
    exact two_eq hc.le (R.d.step_out hx) h.middle.2.1 hx hy h.xy_ne
  let S := F.G R.b 1 T
  obtain ⟨he,ht',_⟩ := hs.low hk.ge
  have hi : R.d.head ∈ S.toRight := by
    rw [S.toRight.eq_univ_of_card (by rw [Fintype.card_fin]; exact ht'.trans hk.symm)]
    exact mem_univ _
  have hw : F.first S [F.B R.b] := Family.first.one (Family.now _ hi) he
  have hv := hs.next hw.flat hw.low (by rw [List.length_singleton,E,hl,hk]; decide)
  obtain ⟨_,_,hv'⟩ := hv.high (by omega) (by decide)
  have hn' : R.d.head ∉ (F.pre [F.B R.b] S).toRight := by
    rw [F.B_right,ite_eq_left hend.symm,he]; exact notMem_empty _
  have hmiss : R.x ∉ (F.G R.b R.e (F.pre [F.B R.b] S)).toRight := by
    rw [F.G_right,ite_eq_right hu,h.even]
    change F.a (F.a (R.d.next R.x)) ∉ (F.pre [F.B R.b] S).toRight
    rw [hfix]; change F.a R.y ∉ _; rw [ha]; exact hn'
  have hh := hv' _ (R.walk 1 (by rw [compl_right,mem_compl]; exact hmiss))
  rw [Family.gain_length,H,hl] at hh; split at hh <;> omega

theorem solve (R : Schedule F) : F.Solved := by
  by_contra hn
  have h := R.tight hn
  have := R.d.pos
  by_cases hl : R.d.L = 1
  · exact h.short hl
  exact h.long (by omega)

end Schedule

namespace Family

/-! ## Quadratic upper bound and non-decreasing weight -/

/-- Even if closed cycles remain outside the cycle, if every outer point is reachable from the cycle
and each merging pair covers all cosets of the subgroup generated by the differences, the quadratic bound holds. -/
theorem rising_reset {m : ℕ} [NeZero m] [Nonempty ι] (F : Family α ι m k) (hm : 3 ≤ m) :
    ∃ w : List α, ∃ y, (∀ x, F.M.evalFrom x w = y) ∧ w.length ≤ (m+k-1)^2 ∧ F.Rises w {y} := by
  obtain ⟨b⟩ := ‹Nonempty ι›
  have hk : 1 ≤ k := (F.d b).pos.trans (F.d b).le
  by_cases hd : F.Different ∨ 4 ≤ m
  · exact solve_large hm hk hd
  have he : m = 3 := by
    have : ¬ 4 ≤ m := fun h => hd (.inr h)
    omega
  subst m
  obtain ⟨R⟩ := Schedule.exists_of_shared (F := F) (fun h => hd (.inl h)) b
  exact R.solve

/-- Theorem 2. Synchronizability is not assumed. -/
theorem short_reset {m : ℕ} [NeZero m] [Nonempty ι] (F : Family α ι m k) (hm : 3 ≤ m) :
    ∃ w : List α, (∃ y, ∀ x, F.M.evalFrom x w = y) ∧ w.length ≤ (m+k-1)^2 := by
  obtain ⟨w,y,hr,hl,_⟩ := F.rising_reset hm
  exact ⟨w,⟨y,hr⟩,hl⟩

/-- Even under the maximum weight, taking preimages one letter at a time from the right increases weight by 0 or 1. -/
theorem canonical_reset {m : ℕ} [NeZero m] [Nonempty ι] [Fintype α]
    (F : Family α ι m k) (hm : 3 ≤ m) :
    ∃ w : List α, ∃ y, (∀ x, F.M.evalFrom x w = y) ∧ w.length ≤ (m+k-1)^2 ∧
      ∀ (u : List α) a (v : List α), w = u ++ a :: v →
        let μ := fun t => ∑ q ∈ F.pre t {y}, CernyMass.canonical F.M q
        μ (a::v) = μ v ∨ μ (a::v) = μ v + 1 := by
  obtain ⟨w,y,hr,hl,hs⟩ := F.rising_reset hm
  refine ⟨w,y,hr,hl,?_⟩
  intro u a v he
  simpa only [F.canonical, W_mass, mass] using hs.step u a v he

end Family

/-- Any point missing from the image of a word is reached from a missing point of an intermediate letter via the remaining suffix. -/
theorem suffix_from_hole {Q : Type} (M : DFA α Q) (w : List α) (y : Q)
    (miss : ∀ x, M.evalFrom x w ≠ y) :
    ∃ u a v z, w = u ++ a :: v ∧ (∀ x, M.step x a ≠ z) ∧ M.evalFrom z v = y := by
  induction w with
  | nil => exact (miss y rfl).elim
  | cons a w ih =>
    by_cases h : ∃ z, M.evalFrom z w = y
    · obtain ⟨z,hz⟩ := h
      exact ⟨[],a,w,z,rfl,fun x he => miss x (by rw [DFA.evalFrom_cons,he,hz]),hz⟩
    obtain ⟨u,b,v,z,he,hb,hz⟩ := ih (fun x hx => h ⟨x,hx⟩)
    exact ⟨a::u,b,v,z,by rw [he,List.cons_append],hb,hz⟩

section Reachability

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem Branch.covers_outer (d : Branch m k) (z : Fin k) :
    ∃ x, d.step x = inr z := by
  by_cases h : z = d.head
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < d.D.card by rw [d.D_card]; decide)
    exact ⟨inl x,by rw [Branch.step,ite_eq_left hx,h]⟩
  have hn : d.next.symm z ≠ d.tail := fun he =>
    h ((d.next.apply_symm_apply z).symm.trans ((congrArg d.next he).trans d.next_tail))
  exact ⟨inr (d.next.symm z),by rw [Branch.step,ite_eq_right hn,d.next.apply_symm_apply]⟩

/-- Dropping reachability from the hypotheses yields a condition equivalent to synchronizability for the Theorem 2 family. -/
theorem sync_iff_reachable [Nonempty ι] (hm : 3 ≤ m)
    (M : DFA α (State m k)) (A : α) (a : Equiv.Perm (Fin k))
    (B : ι → α) (d : ι → Branch m k)
    (rotate : ∀ q, M.step q A = spin a q)
    (branch : ∀ b q, M.step q (B b) = (d b).step q)
    (letters : ∀ t, (∃ b, t = B b) ∨
      ∃ (f : ZMod m → ZMod m) (g : Equiv.Perm (Fin k)), ∀ q, M.step q t = Sum.map f g q)
    (cover : ∀ b, Covered (fun i => (d i).s) (fun i => (d i).r) (d b).D) :
    (∃ w y, ∀ x, M.evalFrom x w = y) ↔
      ∀ z : Fin k, ∃ (x : ZMod m) (v : List α), M.evalFrom (inl x) v = inr z := by
  constructor
  · rintro ⟨w,y,hw⟩ z
    by_cases he : y = inr z
    · exact ⟨0,w,(hw _).trans he⟩
    obtain ⟨_,t,v,(x | q),_,hole,hv⟩ := suffix_from_hole M w (inr z)
      (fun x h => he ((hw x).symm.trans h))
    · exact ⟨x,v,hv⟩
    rcases letters t with ⟨b,rfl⟩ | ⟨f,g,hg⟩
    · obtain ⟨x,hx⟩ := (d b).covers_outer q
      exact (hole x ((branch b x).trans hx)).elim
    exact (hole (inr (g.symm q)) (by rw [hg,Sum.map_inr,g.apply_symm_apply])).elim
  · intro reach
    let F : Family α ι m k := ⟨M,A,a,B,d,rotate,branch,letters,reach,cover⟩
    obtain ⟨w,⟨y,hw⟩,_⟩ := F.short_reset hm
    exact ⟨w,y,hw⟩

end Reachability

namespace Kari

/-- Place 0, 1, 2 on the cycle and 3, 4, 5 outside; the outer points 4, 5 are fixed points of B. -/
def branch : Branch 3 3 where
  s := 0
  r := -1
  ne := by decide
  base := Equiv.refl _
  L := 1
  pos := le_rfl
  le := by decide
  c := fun _ => 0
  inj := by intros; omega
  next := Equiv.refl _
  shift := by intros; omega
  wrap := rfl

def machine : DFA Bool (State 3 3) where
  step x a := if a then spin (Equiv.addRight 1) x else branch.step x
  start := inl 0
  accept := ∅

def family : Family Bool Unit 3 3 where
  M := machine
  A := true
  a := Equiv.addRight 1
  B := fun _ => false
  d := fun _ => branch
  rotate := fun _ => rfl
  branch := fun _ _ => rfl
  letters := by
    rintro (_ | _)
    · exact .inl ⟨(),rfl⟩
    · exact .inr ⟨(· + 1),Equiv.addRight 1,fun _ => rfl⟩
  reach := by
    have h : ∀ z : Fin 3,
        machine.evalFrom (inl 0) (false :: List.replicate z.val true) = inr z := by decide
    exact fun z => ⟨0,_,h z⟩
  cover := by
    have h : ∀ x : ZMod 3, ∃ y ∈ branch.D, x-y = 0 ∨ x-y = branch.r - branch.s := by decide
    intro b x
    obtain ⟨y,hy,hxy⟩ := h x
    refine ⟨y,hy,?_⟩
    rcases hxy with he | he
    · rw [he]; exact AddSubgroup.zero_mem _
    · rw [he]; exact AddSubgroup.subset_closure ⟨(),rfl⟩

theorem short_reset :
    ∃ w : List Bool, (∃ y, ∀ x, machine.evalFrom x w = y) ∧ w.length ≤ 25 :=
  family.short_reset le_rfl

end Kari

end CernyBridge.TwoLayerCycle
