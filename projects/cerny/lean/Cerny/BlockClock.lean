module

public import Cerny.BlockGame
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Size-3 preimages and a quadratic obstruction to collapse rate

We overlay states cycling through m columns with a 2m-step path exiting into the cyclic part.
The letter b resets states to their column representative, while a advances the column by one extra step only at the path exit.
-/

@[expose] public section

namespace CernyBlockClock

open Finset CernyRanks CernyReturn CernyRandomBlocks CernyBlockGame CernyScale
open CernyFixedReduction CernyOverlay
open scoped Fin.NatCast

inductive Letter | a | b deriving DecidableEq
open Letter

abbrev State (m : ℕ) := Fin m ⊕ Fin (2*m)

variable {m : ℕ} [NeZero m]

def col : State m → Fin m
  | .inl i => i
  | .inr t => t.val

def rep (i : Fin m) : State m := if i = 0 then .inr 0 else .inl i

def tick : State m → State m
  | .inl i => .inl (i+1)
  | .inr t => if h : t.val+1 < 2*m then .inr ⟨t.val+1,h⟩ else .inl 1

def machine (m : ℕ) [NeZero m] : DFA Letter (State m) where
  step x l := match l with | a => tick x | b => rep (col x)
  start := .inl 0
  accept := ∅

local notation "M" => machine m
abbrev rot (k : ℕ) := List.replicate k a
def act (w : List Letter) (i : Fin m) := col ((machine m).evalFrom (rep i) w)

@[simp] theorem project (i : Fin m) : col (rep i) = i := by
  by_cases h : i = 0 <;> simp [rep,h,col]

theorem inj : Function.Injective (rep (m := m)) :=
  Function.LeftInverse.injective project

@[simp] theorem reset (x : State m) : (machine m).evalFrom x [b] = rep (col x) := rfl

@[simp] theorem cast_val (i : Fin m) : (i.val : Fin m) = i := Fin.natCast_eq_mk i.isLt

@[simp] theorem cast_two : ((2*m:ℕ):Fin m) = 0 := by
  rw [two_mul,Nat.cast_add,Fin.natCast_self,add_zero]

theorem size (m : ℕ) : Fintype.card (State m) = 3*m := by simp; omega

theorem base (m : ℕ) [NeZero m] : states (machine m) [b] = univ.image rep := by
  ext p
  simp only [states,run,mem_image,mem_univ,true_and,reset]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨col q,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩

theorem rank (m : ℕ) [NeZero m] : (states (machine m) [b]).card = m := by
  rw [base m,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem triples (i : Fin m) :
    (univ.filter (fun x => (machine m).evalFrom x [b] = rep i)).card = 3 := by
  let l : Fin (2*m) := ⟨i.val,by omega⟩
  let r : Fin (2*m) := ⟨m+i.val,by omega⟩
  have eq : univ.filter (fun x => (machine m).evalFrom x [b] = rep i) =
      ({.inl i, .inr l, .inr r} : Finset (State m)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,reset,inj.eq_iff,mem_insert,mem_singleton]
    cases x with
    | inl j => simp [col]
    | inr t =>
      simp only [col,Sum.inr.injEq,reduceCtorEq,false_or]
      rw [Fin.ext_iff,Fin.val_natCast,Fin.ext_iff,Fin.ext_iff]
      change t.val % m = i.val ↔ t.val = i.val ∨ t.val = m+i.val
      by_cases h : t.val < m
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have ne : l ≠ r := by
    have := NeZero.pos m
    intro e
    have h : i.val = m + i.val := congrArg Fin.val e
    omega
  rw [eq,card_insert_of_notMem (by simp),card_pair (by simp [ne])]

theorem cycle (i : Fin m) (k : ℕ) :
    (machine m).evalFrom (.inl i) (rot k) = .inl (i+k) := by
  induction k with
  | zero => simp [rot]
  | succ k ih =>
    rw [rot,List.replicate_succ',DFA.evalFrom_of_append,ih,Nat.cast_succ,← add_assoc]
    rfl

theorem path {k : ℕ} (h : k < 2*m) :
    (machine m).evalFrom (rep 0) (rot k) = .inr ⟨k,h⟩ := by
  induction k with
  | zero => simp [rot,rep]
  | succ k ih =>
    rw [rot,List.replicate_succ',DFA.evalFrom_of_append,ih (by omega)]
    change tick (.inr _) = _
    simp [tick,h]

theorem exit_path (m : ℕ) [NeZero m] :
    (machine m).evalFrom (rep 0) (rot (2*m)) = .inl 1 := by
  have := NeZero.pos m
  have h : 2*m-1 < 2*m := by omega
  conv_lhs => arg 3; rw [show 2*m = (2*m-1)+1 by omega]
  rw [rot,List.replicate_succ',DFA.evalFrom_of_append,path h]
  change tick (.inr _) = _
  simp [tick,show ¬ (2*m-1+1 < 2*m) by omega]

theorem action (k : ℕ) (i : Fin m) :
    act (rot k) i = (if i = 0 ∧ 2*m ≤ k then 1 else i) + k := by
  by_cases h : i = 0
  · subst i
    by_cases l : 2*m ≤ k
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [act,rot,List.replicate_add,DFA.evalFrom_of_append,exit_path,cycle]
      simp [col]
    · simp [act,path (show k < 2*m by omega),col,l]
  · simp [act,rep,h,cycle,col]

theorem join (w z : List Letter) (i : Fin m) :
    act (w ++ b :: z) i = act z (act w i) := by
  rw [act,DFA.evalFrom_of_append,DFA.evalFrom_cons]
  rfl

theorem after (w : List Letter) (i : Fin m) :
    (machine m).evalFrom (rep i) (w++[b]) = rep (act w i) := by
  rw [DFA.evalFrom_of_append,reset,act]

theorem sizes (w : List Letter) :
    (states M ([b]++w++[b])).card = (univ.image (act (m := m) w)).card := by
  rw [List.append_assoc,← states_append,base,image_image]
  have eq : (fun q : State m => (machine m).evalFrom q (w++[b])) ∘ rep =
      rep ∘ act w := funext (after w)
  rw [eq,← image_image,card_image_of_injective _ inj]

/-- Sends 0 to 1 and then shifts back by one column; decrements the column index by one each step until it reaches 0. -/
def drain (m : ℕ) : ℕ → List Letter
  | 0 => []
  | k+1 => rot (2*m+(m-1)) ++ b :: drain m k

theorem drain_step (i : Fin m) :
    (act (rot (2*m+(m-1))) i).val = i.val-1 := by
  have hm := NeZero.pos m
  have z : ((m-1:ℕ):Fin m) + 1 = 0 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hm,Fin.natCast_self]
  rw [action,Nat.cast_add,cast_two,zero_add]
  split
  · next h => rw [h.1,add_comm,z,Fin.val_zero]
  · next h =>
      have ne : i.val ≠ 0 := fun e => h ⟨Fin.ext e,by omega⟩
      have eq : i = ((i.val-1:ℕ):Fin m) + 1 := by
        rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ i.val by omega),cast_val]
      conv_lhs => rw [eq,add_assoc,add_comm (1:Fin m),z,add_zero]
      exact Fin.val_cast_of_lt (by omega)

theorem drain_val (i : Fin m) (k : ℕ) : (act (drain m k) i).val = i.val-k := by
  induction k generalizing i with
  | zero => simp [act,drain]
  | succ k ih =>
    rw [drain,join,ih,drain_step]
    omega

def word (m : ℕ) := b :: (drain m (m-1) ++ [b])

theorem synced (x : State m) : (machine m).evalFrom x (word m) = rep 0 := by
  rw [word,DFA.evalFrom_cons]
  change (machine m).evalFrom (rep (col x)) _ = _
  rw [after]
  congr 1
  exact Fin.ext (by rw [drain_val,Fin.val_zero]; omega)

theorem short_sync (m : ℕ) [NeZero m] : Sync (machine m) :=
  ⟨word m,rep 0,synced⟩

theorem strong (m : ℕ) [NeZero m] : Strong Letter (State m) (machine m) := by
  intro x y
  cases y with
  | inl i =>
    refine ⟨word m ++ (rot (2*m) ++ rot (i-1).val),?_⟩
    rw [DFA.evalFrom_of_append,synced,DFA.evalFrom_of_append,exit_path,cycle,
      cast_val,add_comm,sub_add_cancel]
  | inr t =>
    exact ⟨word m ++ rot t.val,by rw [DFA.evalFrom_of_append,synced,path t.isLt]⟩

/-- Any run of letter a shorter than 2m acts as a permutation of columns.
    No matter how long the run is, at most one column is lost. -/
theorem pure (k : ℕ) :
    2*m * (m - (univ.image (act (m := m) (rot k))).card) ≤ k := by
  by_cases h : 2*m ≤ k
  · have inj : Set.InjOn (act (m := m) (rot k)) ↑(univ.erase (0:Fin m)) := by
      intro i hi j hj eq
      have ni := (mem_erase.mp hi).1
      have nj := (mem_erase.mp hj).1
      simpa [action,ni,nj] using eq
    have le := card_le_card (image_mono (f := act (m := m) (rot k)) (erase_subset 0 univ))
    rw [card_image_iff.mpr inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    exact (Nat.mul_le_mul_left (2*m) (show _ ≤ 1 by omega)).trans (by simpa)
  · have inj : Function.Injective (act (m := m) (rot k)) := by
      intro i j eq
      simpa [action,h] using eq
    simp [card_image_of_injective _ inj]

omit [NeZero m] in
private theorem compose (f g : Fin m → Fin m) :
    m - (univ.image (g ∘ f)).card ≤
      (m - (univ.image f).card) + (m - (univ.image g).card) := by
  have h := card_union_le ((univ.image f).image g) ((univ \ univ.image f).image g)
  rw [← image_union,union_sdiff_of_subset (subset_univ _),image_image] at h
  have l := card_image_le (s := univ \ univ.image f) (f := g)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at l
  omega

private theorem many_b (k : ℕ) (i : Fin m) :
    (machine m).evalFrom (rep i) (List.replicate k b) = rep i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',DFA.evalFrom_of_append,ih,reset,project]

theorem budget (w : List Letter) :
    2*m * (m - (univ.image (act (m := m) w)).card) ≤ w.length := by
  induction w using List.replicateRecOn with
  | h0 => exact pure 0
  | hr c k _ =>
    cases c with
    | a => rw [List.length_replicate]; exact pure k
    | b =>
      have e : act (m := m) (List.replicate k b) = id := by ext i; simp [act,many_b]
      simp [e]
  | hi c d k w ne _ ih =>
    cases c with
    | b =>
      have e : act (m := m) (List.replicate k b ++ d :: w) = act (d :: w) := by
        funext i
        rw [act,DFA.evalFrom_of_append,many_b,act]
      rw [e,List.length_append]
      exact ih.trans (Nat.le_add_left ..)
    | a =>
      cases d with
      | a => exact (ne rfl).elim
      | b =>
        have eq : act (m := m) (rot k ++ b :: w) = act (b :: w) ∘ act (rot k) := by
          funext i
          rw [join,Function.comp_apply]
          simp only [act,DFA.evalFrom_cons]
          change _ = col ((machine m).evalFrom (rep (col (rep _))) w)
          rw [project]
        rw [eq,List.length_append,List.length_replicate]
        apply le_trans (Nat.mul_le_mul_left _ (compose ..))
        rw [Nat.mul_add]
        exact add_le_add (pure k) ih

theorem rate (w : List Letter) :
    m * (broken M [b] w).card ≤ w.length := by
  have bnd := (bounds M [b] w).2
  have e := loss M [b] w
  rw [sizes,rank] at e
  have upper := budget (m := m) w
  rw [show m - (univ.image (act (m := m) w)).card = (missing M [b] w).card by omega] at upper
  linarith only [upper,Nat.mul_le_mul_left m bnd]

theorem expected_cost {P : Mix Letter} {d : ℝ} (h : Covers M [b] P d) :
    d * (m:ℝ)^2 ≤ P.length := by
  have lo := h.total
  rw [rank] at lo
  have hi : P.mean (fun w => (m:ℝ) * (broken M [b] w).card) ≤ P.length := by
    exact P.mono fun w => by exact_mod_cast rate (m := m) w
  rw [Mix.mul] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) m)]

theorem at_n (w : List Letter) (l : w.length ≤ 3*m) :
    (broken M [b] w).card ≤ 2 := by
  have bnd := (bounds M [b] w).2
  have e := loss M [b] w
  rw [sizes,rank] at e
  have c := budget (m := m) w
  have h : m - (univ.image (act (m := m) w)).card < 2 := by
    by_contra! ge
    have hmul := Nat.mul_le_mul_left (2*m) ge
    have := NeZero.pos m
    omega
  omega

end CernyBlockClock
