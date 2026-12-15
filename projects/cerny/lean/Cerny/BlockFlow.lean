module

public import Cerny.BlockClock
public import Cerny.BlockLaw

/-!
# Preimages of sizes 1 and 3 and the direction of change

Add one state to each column of the 3-state example. The final letter c splits
each column into two groups of sizes 1 and 3. Reading a or b even once merges
two states in a column; we count the columns whose merged state is sent back
into the larger group.
-/

@[expose] public section

namespace CernyBlockFlow

open Finset CernyRanks CernyReturn CernyFixedReduction CernyRandomBlocks CernyBlockDrift
open scoped Fin.NatCast

inductive Letter | a | b | c deriving DecidableEq
open Letter

abbrev State (m : ℕ) := Fin m ⊕ CernyBlockClock.State m
variable {m : ℕ} [NeZero m]

abbrev C (i : Fin m) : State m := .inl i
abbrev F (i : Fin m) : State m := .inr (.inl i)
abbrev D (t : Fin (2*m)) : State m := .inr (.inr t)

def lift : CernyBlockClock.State m → State m
  | .inl i => C i
  | .inr t => D t

def forget : State m → CernyBlockClock.State m
  | .inl i => .inl i
  | .inr x => x

def tag : State m → State m
  | .inl i => C i
  | .inr x => F (CernyBlockClock.col x)

def machine (m : ℕ) [NeZero m] : DFA Letter (State m) where
  step x l := match l with
    | a => lift (CernyBlockClock.tick (forget x))
    | b => lift (CernyBlockClock.rep (CernyBlockClock.col (forget x)))
    | c => tag x
  start := C 0
  accept := ∅

local notation "M" => machine m
local notation "O" => CernyBlockClock.machine m

def embed : CernyBlockClock.Letter → Letter
  | .a => a
  | .b => b

theorem old (x : CernyBlockClock.State m) (w : List CernyBlockClock.Letter) :
    (M).evalFrom (lift x) (w.map embed) = lift ((O).evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons,DFA.evalFrom_cons,DFA.evalFrom_cons,← ih]
    cases x <;> cases l <;> rfl

def reset (m : ℕ) := b :: (CernyBlockClock.word m).map embed

theorem fixed (x : State m) : (M).evalFrom x (reset m) = D 0 := by
  rw [reset,DFA.evalFrom_cons]
  change (M).evalFrom (lift (CernyBlockClock.rep (CernyBlockClock.col (forget x)))) _ = _
  rw [old,CernyBlockClock.synced]
  simp [CernyBlockClock.rep,lift,D]

theorem sync (m : ℕ) [NeZero m] : Sync (machine m) := ⟨reset m,D 0,fixed⟩

theorem strong (m : ℕ) [NeZero m] : Strong Letter (State m) (machine m) := by
  intro x y
  obtain ⟨w,hw⟩ := CernyBlockClock.strong m (.inr 0) (forget y)
  have reach : (machine m).evalFrom x (reset m ++ w.map embed) = lift (forget y) := by
    rw [DFA.evalFrom_of_append,fixed]
    change (machine m).evalFrom (lift (.inr 0)) _ = _
    rw [old,hw]
  rcases y with i | (i | t)
  · exact ⟨_,reach⟩
  · let t : Fin (2*m) := ⟨i.val,by omega⟩
    obtain ⟨u,hu⟩ := CernyBlockClock.strong m (.inr 0) (.inr t)
    refine ⟨reset m ++ u.map embed ++ [c],?_⟩
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,fixed]
    change (machine m).evalFrom ((machine m).evalFrom (lift (.inr 0)) _) _ = _
    rw [old,hu]
    change F (i.val:Fin m) = F i
    rw [CernyBlockClock.cast_val]
  · exact ⟨_,reach⟩

theorem order (m : ℕ) : Fintype.card (State m) = 4*m := by simp; omega

theorem base (m : ℕ) [NeZero m] :
    states (machine m) [c] = (univ.image C) ∪ (univ.image F) := by
  ext q
  simp only [states,run,mem_image,mem_union,mem_univ,true_and]
  change (∃ x : State m, tag x = q) ↔ _
  constructor
  · rintro ⟨i | x,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨C i,rfl⟩
    · exact ⟨F i,rfl⟩

theorem rank (m : ℕ) [NeZero m] : (states (machine m) [c]).card = 2*m := by
  rw [base m,card_union_of_disjoint (by simp [disjoint_left,C,F]),
    card_image_of_injective _ (by intro i j; simp [C]),
    card_image_of_injective _ (by intro i j; simp [F])]
  simp [two_mul]

theorem lone (i : Fin m) : size M [c] (C i) = 1 := by
  have f : CernyProfile.fiber M [c] (C i) = {C i} := by
    ext x
    rw [CernyProfile.mem_fiber,mem_singleton]
    change tag x = C i ↔ x = C i
    cases x <;> simp [tag,F,C]
  simp [size,f]

theorem three (i : Fin m) : size M [c] (F i) = 3 := by
  have f : CernyProfile.fiber M [c] (F i) =
      (univ.filter fun x => (O).evalFrom x [.b] = CernyBlockClock.rep i).image Sum.inr := by
    ext x
    rw [CernyProfile.mem_fiber]
    change tag x = F i ↔ _
    cases x <;> simp [tag,F,C,CernyBlockClock.machine,CernyBlockClock.inj.eq_iff]
  rw [size,f,card_image_of_injective _ Sum.inr_injective,CernyBlockClock.triples]

/-- Number of starting columns entering the larger group after reading the word. -/
def cost (m : ℕ) [NeZero m] (w : List Letter) : ℕ :=
  ∑ i : Fin m, if ((machine m).evalFrom (C i) w).isRight then 1 else 0

variable {w : List Letter}

theorem cost_nil (m : ℕ) [NeZero m] : cost m [] = 0 := by simp [cost,C]

theorem cost_a (m : ℕ) [NeZero m] (w : List Letter) : cost m (a :: w) = cost m w :=
  Equiv.sum_comp (Equiv.addRight (1:Fin m))
    (fun i => if ((machine m).evalFrom (C i) w).isRight then 1 else (0:ℕ))

theorem cost_c (m : ℕ) [NeZero m] (w : List Letter) : cost m (c :: w) = cost m w := rfl

theorem silent (w : List Letter) :
    (∀ x : State m, (M).evalFrom x (w ++ [c]) = tag x) ∧ cost m w = 0 ∨
    (∀ i : Fin m, (M).evalFrom (F i) w = (M).evalFrom (C i) w) := by
  induction w with
  | nil => exact Or.inl ⟨fun _ => rfl,cost_nil _⟩
  | cons l w ih =>
    cases l with
    | a => exact Or.inr fun _ => rfl
    | b => exact Or.inr fun _ => rfl
    | c =>
      rcases ih with ⟨eq,g⟩ | eq
      · refine Or.inl ⟨fun x => ?_,g⟩
        change (M).evalFrom (tag x) (w++[c]) = _
        rw [eq]
        cases x <;> rfl
      · exact Or.inr eq

/-- To distinguish the results from D and C while sending at least one C state
    to the right, the word must first repeat a until the exit. -/
private theorem delay (pos : cost m w ≠ 0) (t : Fin (2*m))
    (ne : (M).evalFrom (D t) w ≠ (M).evalFrom (C (t.val:Fin m)) w) :
    ∃ u, cost m w = cost m u ∧ 2*m-t.val + u.length ≤ w.length := by
  induction w generalizing t with
  | nil => exact (pos (cost_nil m)).elim
  | cons l w ih =>
    cases l with
    | b => exact (ne rfl).elim
    | c =>
      rcases silent (m := m) w with ⟨_,h⟩ | h
      · exact (pos h).elim
      · exact (ne (h _)).elim
    | a =>
      rw [cost_a] at pos ⊢
      by_cases e : t.val+1 < 2*m
      · have next : (M).evalFrom (D ⟨t.val+1,e⟩) w ≠
            (M).evalFrom (C ((t.val+1:ℕ):Fin m)) w := by
          rw [Nat.cast_succ]
          simpa only [DFA.evalFrom_cons,machine,forget,CernyBlockClock.tick,e,↓reduceDIte,lift,
            D,C] using ne
        obtain ⟨u,h,le⟩ := ih pos ⟨_,e⟩ next
        exact ⟨u,h,by simp only [List.length_cons]; simp only at le; omega⟩
      · exact ⟨w,rfl,by simp only [List.length_cons]; omega⟩

private theorem one (m : ℕ) [NeZero m] (w : List Letter) :
    cost m (b :: w) ≤ cost m w + 1 ∧
    ((machine m).evalFrom (D 0) w = (machine m).evalFrom (C 0) w →
      cost m (b :: w) = cost m w) := by
  let h (x : State m) : ℕ := if ((machine m).evalFrom x w).isRight then 1 else 0
  have line : cost m (b :: w) + h (C 0) = cost m w + h (D 0) := by
    unfold cost
    rw [← add_sum_erase _ _ (mem_univ (0:Fin m)),
      ← add_sum_erase _ (fun i => if ((machine m).evalFrom (C i) w).isRight then 1 else 0)
        (mem_univ (0:Fin m))]
    have keep (i : Fin m) (hi : i ∈ univ.erase (0:Fin m)) :
        (machine m).evalFrom (C i) (b :: w) = (machine m).evalFrom (C i) w := by
      rw [DFA.evalFrom_cons]
      have eq : (machine m).step (C i) b = C i := by
        simp [machine,C,forget,CernyBlockClock.rep,CernyBlockClock.col,(mem_erase.mp hi).1,lift]
      rw [eq]
    have zero : (machine m).evalFrom (C 0) (b :: w) = (machine m).evalFrom (D 0) w := by
      rw [DFA.evalFrom_cons]
      have eq : (machine m).step (C 0) b = D 0 := by
        simp [machine,C,D,forget,CernyBlockClock.rep,CernyBlockClock.col,lift]
      rw [eq]
    rw [zero, sum_congr (s₂ := univ.erase (0:Fin m))
      (g := fun i => if ((machine m).evalFrom (C i) w).isRight then 1 else 0)
      rfl (fun i hi => by rw [keep i hi])]
    unfold h
    omega
  refine ⟨by have : h (D 0) ≤ 1 := by unfold h; split <;> omega
             omega, fun eq => ?_⟩
  unfold h at line
  rw [eq] at line
  omega

theorem bound (m : ℕ) [NeZero m] (w : List Letter) :
    2*m * cost m w ≤ w.length + 2*m := by
  induction w using WellFounded.induction (measure (fun z : List Letter => z.length)).wf with
  | h w ih =>
    cases w with
    | nil => simp [cost_nil]
    | cons l w =>
      have small := ih w (show w.length < (l::w).length by simp)
      cases l with
      | a => rw [cost_a,List.length_cons]; omega
      | c => rw [cost_c,List.length_cons]; omega
      | b =>
        obtain ⟨le,eq⟩ := one m w
        by_cases p : cost m w = 0
        · have := Nat.mul_le_mul_left (2*m) le
          rw [p] at this
          omega
        by_cases e : (machine m).evalFrom (D 0) w = (machine m).evalFrom (C 0) w
        · rw [eq e,List.length_cons]; omega
        obtain ⟨u,hu,l⟩ := delay p 0 (by simpa using e)
        simp only [Fin.val_zero,Nat.sub_zero] at l
        have up := ih u (show u.length < (b::w).length by simp only [List.length_cons]; omega)
        have paid := Nat.mul_le_mul_left (2*m) le
        rw [hu,mul_add,mul_one] at paid
        rw [List.length_cons]
        omega

theorem weight_eq (x : State m) : weight M 6 [c] x = if x.isRight then 3 else 1 := by
  unfold weight
  change ((min (size M [c] (tag x)) (6+1):ℕ):ℝ) = _
  cases x <;> simp [tag,lone,three]

theorem moved_bound (w : List Letter) : (moved M 6 [c] w).card ≤ 2*m := by
  refine le_trans ?_ (rank m).le
  apply card_le_card
  intro q hq
  obtain ⟨_,_,ne⟩ := mem_filter.mp hq
  by_contra omitQ
  apply ne
  have empty (u : List Letter) : CernyProfile.fiber M (u++[c]) q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have eq := (CernyProfile.mem_fiber M).mp hx
    rw [DFA.evalFrom_of_append] at eq
    exact omitQ (mem_image.mpr ⟨_,mem_univ _,eq⟩)
  exact congrArg Finset.card ((empty w).trans (empty []).symm)

private theorem slope (e : ∀ i : Fin m, (M).evalFrom (F i) w = (M).evalFrom (C i) w) :
    drift M 6 [c] w ≤ 4*(cost m w:ℝ)-2*m := by
  let f (x : State m) := weight M 6 [c] ((M).evalFrom x w) - weight M 6 [c] x
  have matchSum (i : Fin m) :
      f (C i) + f (F i) =
      4*(((if ((M).evalFrom (C i) w).isRight then 1 else 0):ℕ):ℝ)-2 := by
    unfold f
    rw [e]
    simp only [weight_eq,C,F,Sum.isRight_inr,Sum.isRight_inl,Bool.false_eq_true,↓reduceIte]
    split <;> norm_num
  have drop : ∑ t : Fin (2*m), f (D t) ≤ 0 := by
    apply sum_nonpos
    intro t _
    unfold f
    rw [weight_eq,weight_eq]
    change _ - 3 ≤ (0:ℝ)
    split <;> norm_num
  rw [drift_eq]
  change ∑ x : State m, f x ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  refine le_trans (add_le_of_nonpos_right drop) ?_
  change ∑ i : Fin m, f (C i) + ∑ i : Fin m, f (F i) ≤ _
  rw [← sum_add_distrib]
  simp only [matchSum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_sum,cost,Nat.cast_sum]
  linarith

theorem direction (m : ℕ) [NeZero m] (w : List Letter) :
    score (machine m) 6 [c] w = 0 ∨
    (m:ℝ) * score (machine m) 6 [c] w ≤ 4*w.length + (8-2*(m:ℝ))*m := by
  rcases silent (m := m) w with ⟨quiet,_⟩ | same
  · left
    have eq (q : State m) : size (machine m) (w++[c]) q = size (machine m) [c] q := by
      apply congrArg Finset.card
      ext x
      rw [CernyProfile.mem_fiber,CernyProfile.mem_fiber,quiet]
      rfl
    simp [score,moved,drift,flow,eq]
  · right
    have limit : 2*(m:ℝ)*cost m w ≤ (w.length:ℝ)+2*m := by exact_mod_cast bound m w
    have changed : ((moved (machine m) 6 [c] w).card:ℝ) ≤ 2*m := by exact_mod_cast moved_bound w
    have up : score (machine m) 6 [c] w ≤ 8*(cost m w:ℝ)-2*m := by
      unfold score
      linarith only [changed,slope same]
    linarith only [limit,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) m)]

theorem blocked (hm : 8 ≤ m) (w : List Letter) (l : 4*w.length ≤ m^2) :
    score M 6 [c] w ≤ 0 := by
  rcases direction m w with zero | upper
  · exact zero.le
  have len : 4*(w.length:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast l
  have big : (8:ℝ) ≤ m := by exact_mod_cast hm
  have pm : (0:ℝ) < m := by linarith
  apply nonpos_of_mul_nonpos_right _ pm
  linarith only [upper,len,mul_le_mul_of_nonneg_right big pm.le]

open CernyOverlay CernyFixedDepth

theorem high (hm : 8 ≤ m) : Fintype.card (State m) < 3 * rest M [c] := by
  rw [order,rest,rank]
  omega

/-- Under a quadratic length bound on every word, no distribution satisfies the sufficient condition. -/
theorem impossible (hm : 8 ≤ m) (P : Mix Letter)
    (short : ∀ w ∈ P.words, 4*w.length ≤ m^2) :
    P.mean (score M 6 [c]) ≤ 0 := by
  rw [Mix.mean]
  exact sum_nonpos fun w hw => mul_nonpos_of_nonneg_of_nonpos (P.pos w hw) (blocked hm w (short w hw))

theorem linear_cost (hm : 8 ≤ m) (P : Mix Letter) :
    (m:ℝ) * P.mean (score M 6 [c]) ≤ 4*P.length := by
  unfold Mix.length
  rw [← Mix.mul,← Mix.mul]
  apply P.mono
  intro u
  rcases direction m u with e | le
  · rw [e,mul_zero]; positivity
  · have big : (8:ℝ) ≤ m := by exact_mod_cast hm
    exact le.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [big]) (by positivity)))

private theorem reset_len (m : ℕ) [NeZero m] : (reset m).length ≤ 3*m^2 := by
  have pos := NeZero.pos m
  have e (k : ℕ) : (CernyBlockClock.drain m k).length = 3*m*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [CernyBlockClock.drain,CernyBlockClock.rot,List.length_append,
        List.length_replicate,List.length_cons,ih,Nat.mul_succ]
      omega
  simp only [reset,CernyBlockClock.word,List.length_cons,List.length_map,List.length_append,
    e,List.length_nil]
  have d : 3*m*(m-1)+3*m = 3*m^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]; ring
  omega

theorem reset_drift (m : ℕ) [NeZero m] : drift (machine m) 6 [c] (reset m) = 2*m := by
  rw [drift_eq]
  simp only [fixed,weight_eq,Fintype.sum_sum_type,Sum.isRight_inl,Sum.isRight_inr,
    D,↓reduceIte,Bool.false_eq_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem reset_moves (m : ℕ) [NeZero m] : m ≤ (moved (machine m) 6 [c] (reset m)).card := by
  have sub : univ.image C ⊆ moved (machine m) 6 [c] (reset m) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    have e : CernyProfile.fiber (machine m) (reset m ++ [c]) (C i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have eq := (CernyProfile.mem_fiber _).mp hx
      rw [DFA.evalFrom_of_append,fixed] at eq
      exact Sum.inr_ne_inl eq
    apply mem_filter.mpr
    rw [lone]
    exact ⟨mem_univ _,by omega,by rw [size,e,card_empty]; decide⟩
  simpa only [card_image_of_injective _ (by intro i j; simp [C] : Function.Injective (@C m)),
    card_univ,Fintype.card_fin] using card_le_card sub

/-- For the same automaton, a mixture of two words suffices if only the expected word length is constrained. -/
theorem rare (m : ℕ) [NeZero m] :
    ∃ P : Mix Letter, P.length ≤ (m:ℝ) ∧
      1 < 2*(3:ℝ) * P.mean (fun w => (moved (machine m) 6 [c] w).card) ∧
      -1 ≤ 8*(3:ℝ) * P.mean (drift (machine m) 6 [c]) := by
  have pos : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have p : (0:ℝ) < m := by linarith
  let μ := 1/(4*(m:ℝ))
  let prob (w : List Letter) := if w = [] then 1-μ else μ
  have ne : reset m ≠ [] := by simp [reset]
  let P : Mix Letter := ⟨{[],reset m},prob,by
    intro w _
    unfold prob μ
    split
    · have : 1/(4*(m:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · positivity, by simp [prob,ne,Ne.symm ne]⟩
  have mix (f : List Letter → ℝ) : P.mean f = (1-μ)*f [] + μ*f (reset m) := by
    simp [P,Mix.mean,prob,ne,Ne.symm ne]
  refine ⟨P,?_,?_,?_⟩
  · rw [Mix.length,mix,List.length_nil,Nat.cast_zero,mul_zero,zero_add]
    have l : ((reset m).length:ℝ) ≤ 3*(m:ℝ)^2 := by exact_mod_cast reset_len m
    unfold μ
    field_simp
    nlinarith
  · rw [mix]
    have e : moved (machine m) 6 [c] [] = ∅ := by simp [moved]
    rw [e,card_empty,Nat.cast_zero,mul_zero,zero_add]
    have l : (m:ℝ) ≤ (moved (machine m) 6 [c] (reset m)).card := by
      exact_mod_cast reset_moves m
    unfold μ
    field_simp
    linarith
  · rw [mix,reset_drift]
    have e : drift (machine m) 6 [c] [] = 0 := by simp [drift,flow]
    rw [e,mul_zero,zero_add]
    unfold μ
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)

/-- Since C i is the unique preimage of C i under c, this is a single-state test. -/
noncomputable def test (i : Fin m) (w : List Letter) : ℝ :=
  if size M (w++[c]) (C i) ≠ 1 then 1 else 0

private theorem price_of (hm : 8 ≤ m) (w : List Letter) (x : ℝ) (unit : x ≤ 1)
    (idle : (∀ q, (M).evalFrom q (w++[c]) = tag q) → x = 0) :
    2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2*x ≤ 4*w.length ∧
    (2*w.length ≤ m^2 → 2*drift M 6 [c] w + (m:ℝ)*x ≤ 0) := by
  rcases silent (m := m) w with ⟨quiet,_⟩ | same
  · have eq (q : State m) : size M (w++[c]) q = size M [c] q := by
      apply congrArg Finset.card
      ext x
      simp only [CernyProfile.mem_fiber,quiet]
      rfl
    simp [drift,flow,eq,idle quiet]
  · have big : (8:ℝ) ≤ m := by exact_mod_cast hm
    have costW : 2*(m:ℝ)*cost m w ≤ w.length + 2*(m:ℝ) := by exact_mod_cast bound m w
    have pos : (0:ℝ) < m := by positivity
    have base : 2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2 ≤ 4*w.length := by
      linarith only [costW,mul_le_mul_of_nonneg_left (slope same) pos.le,
        mul_le_mul_of_nonneg_left big pos.le]
    constructor
    · linarith only [base,mul_le_mul_of_nonneg_left unit (by positivity : 0 ≤ 3*(m:ℝ)^2)]
    · intro short
      have t : 2*(w.length:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast short
      apply nonpos_of_mul_nonpos_right _ pos
      linarith only [t,base,mul_le_mul_of_nonneg_left unit (sq_nonneg (m:ℝ))]

/-- Once C and F merge, they remain merged after appending any word. -/
noncomputable def joined (m : ℕ) [NeZero m] (w : List Letter) : ℝ := by
  classical
  exact if ∀ i : Fin m, (machine m).evalFrom (F i) w = (machine m).evalFrom (C i) w then 1 else 0

theorem stays (m : ℕ) [NeZero m] (u v : List Letter) : joined m u ≤ joined m (u++v) := by
  classical
  unfold joined
  split
  · next yes => simp [DFA.evalFrom_of_append,yes]
  · split <;> norm_num

theorem joined_price (hm : 8 ≤ m) (w : List Letter) :
    2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2*joined m w ≤ 4*w.length := by
  classical
  refine (price_of hm w _ (by unfold joined; split <;> norm_num) ?_).1
  intro quiet
  unfold joined
  refine ite_eq_right ?_
  intro same
  have e := same 0
  have h := quiet (F 0)
  rw [DFA.evalFrom_of_append,e,← DFA.evalFrom_of_append,quiet] at h
  exact Sum.inl_ne_inr h

private theorem price (hm : 8 ≤ m) (i : Fin m) (w : List Letter) :
    2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2*test i w ≤ 4*w.length ∧
    (2*w.length ≤ m^2 → 2*drift M 6 [c] w + (m:ℝ)*test i w ≤ 0) := by
  apply price_of hm w _ (by unfold test; split <;> norm_num)
  intro quiet
  have eq : size M (w++[c]) (C i) = size M [c] (C i) := by
    apply congrArg Finset.card
    ext x
    simp only [CernyProfile.mem_fiber,quiet]
    rfl
  simp [test,eq,lone]

/-- A test at a single specified state and one average bound already force
    quadratic length with positive probability, and at least linear expected word length. -/
theorem single (hm : 8 ≤ m) (P : Mix Letter) (i : Fin m)
    (probe : 1 ≤ 4*(m:ℝ)*P.mean (test i))
    (balanced : -1 ≤ 24*P.mean (drift M 6 [c])) :
    (∃ w ∈ P.words, 0 < P.p w ∧ m^2 < 2*w.length) ∧ (m:ℝ) ≤ 6*P.length := by
  constructor
  · by_contra! short
    have hi : P.mean (fun w => 2*drift M 6 [c] w + (m:ℝ)*test i w) ≤ 0 := by
      apply sum_nonpos
      intro w hw
      rcases (P.pos w hw).eq_or_lt with zero | pos
      · simp [← zero]
      · exact mul_nonpos_of_nonneg_of_nonpos pos.le ((price hm i w).2 (short w hw pos))
    rw [Mix.add,Mix.mul,Mix.mul] at hi
    linarith only [hi,probe,balanced]
  · have hi := P.mono (f := fun w => 2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2*test i w)
      (g := fun w => 4*(w.length:ℝ)) fun w => (price hm i w).1
    rw [Mix.add,Mix.mul,Mix.mul,Mix.mul] at hi
    unfold Mix.length
    have pos := Nat.cast_nonneg (α := ℝ) m
    linarith only [hi,mul_le_mul_of_nonneg_left probe pos,mul_le_mul_of_nonneg_left balanced pos]

/-- The same conclusion follows from tests on sets of size at most 6 and an error bound on the average. -/
theorem tradeoff (hm : 8 ≤ m) (P : Mix Letter) (det : Detects M 6 P)
    (bias : 168 * CernyBlockLaw.error M P ≤ 1) :
    (∃ w ∈ P.words, 0 < P.p w ∧ m^2 < 2*w.length) ∧ (m:ℝ) ≤ 6 * P.length := by
  apply single hm P 0
  · have mem : C 0 ∈ states M [c] := mem_image.mpr ⟨C 0,mem_univ _,rfl⟩
    obtain ⟨non,out⟩ := proper (high hm) mem
    have small : (CernyProfile.fiber M [c] (C 0)).card ≤ 6 := (lone 0).le.trans (by decide)
    have d := det _ non out small
    rw [order] at d
    have e : (CernyProfile.fiber M [c] (C 0)).card = 1 := lone 0
    simp only [pre_eq,e,Nat.cast_mul,Nat.cast_ofNat] at d
    exact (div_le_iff₀' (by positivity : (0:ℝ) < 4*m)).mp d
  · have lo := CernyBlockLaw.charge M P 6 [c]
    norm_num at lo
    linarith only [lo,bias]

/-- Linear expected word length is achievable for all subsets in this family of automata. -/
theorem attainable (m : ℕ) [NeZero m] :
    ∃ P : Mix Letter, P.words.card ≤ 4*m+1 ∧ CernyBlockLaw.Balanced (machine m) P ∧
      Detects (machine m) (4*m) P ∧ 4*P.length ≤ 3*(m:ℝ)+4 := by
  have big : 2 ≤ Fintype.card (State m) := by
    rw [order]
    have := NeZero.pos m
    omega
  obtain ⟨P,r,b,d,l⟩ := CernyBlockLaw.reset_law (strong m) big (reset m) (D 0) fixed
  rw [order] at r d l
  have u : ((reset m).length:ℝ) ≤ 3*(m:ℝ)^2 := by exact_mod_cast reset_len m
  push_cast at l
  have p : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  refine ⟨P,r,b,d,le_of_mul_le_mul_left ?_ p⟩
  linarith only [l,u]

end CernyBlockFlow
