module

public import Cerny.BlockFlow
public import Cerny.BlockTail
import Mathlib.Tactic.FieldSimp

/-!
# Limitations of Choosing Short Words in Advance

Each column is a four-state set. Any word of length less than 4m changes the preimage
cardinality of at most four columns. If every column is detected with probability at least 1/(4m),
then C and F merge with constant probability, and no subsequent letter can undo this merge.
-/

@[expose] public section

namespace CernyBlockColumns

open Finset CernyBlockFlow CernyBlockFlow.Letter CernyBlockTail CernyBlockDrift
open CernyOverlay CernyRandomBlocks CernyBlockLaw
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]
local notation "M" => machine m

def column (x : State m) : Fin m := CernyBlockClock.col (forget x)
def dst (w : List Letter) (x : State m) : Fin m := column ((M).evalFrom x w)
def total (w : List Letter) (f : Fin m → ℕ) := ∑ i : Fin m, f (dst w (C i))

private theorem colF (w : List Letter) (i : Fin m) : dst w (F i) = dst w (C i) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | a | b => rfl
    | c => exact ih

private theorem total_a (w : List Letter) (f : Fin m → ℕ) : total (a::w) f = total w f :=
  Equiv.sum_comp (Equiv.addRight (1:Fin m)) (fun i => f (dst w (C i)))

private theorem total_b (w : List Letter) (f : Fin m → ℕ) :
    total (b::w) f + f (dst w (C 0)) = total w f + f (dst w (D 0)) := by
  have eq (i : Fin m) (h : i ∈ univ.erase (0:Fin m)) :
      f (dst (b::w) (C i)) = f (dst w (C i)) := by
    have ne := (mem_erase.mp h).1
    change f (dst w (lift (CernyBlockClock.rep i))) = _
    simp [CernyBlockClock.rep,ne,lift,C]
  have zero : dst (b::w) (C (0:Fin m)) = dst w (D 0) := by
    change dst w (lift (CernyBlockClock.rep 0)) = _
    simp [CernyBlockClock.rep,lift,D]
  unfold total
  have mem : (0:Fin m) ∈ univ := mem_univ _
  rw [← add_sum_erase _ (fun i => f (dst (b::w) (C i))) mem,
    ← add_sum_erase _ (fun i => f (dst w (C i))) mem, sum_congr rfl eq, zero]
  omega

/-- The first k states on the path land in the regular column, and the rest land in the column shifted by one. -/
private def Shift (w : List Letter) (k : ℕ) :=
  ∀ j : Fin (2*m), dst w (D j) =
    dst w (C (if j.val < k then (j.val:Fin m) else (j.val:Fin m)+1))

private def Regular (m : ℕ) [NeZero m] (w : List Letter) (k : ℕ) :=
  (∀ f : Fin m → ℕ, total w f = ∑ i, f i) ∨
  (4*m < k+w.length ∧ ∃ r s : Fin m, ∀ f : Fin m → ℕ, total w f + f r = (∑ i, f i) + f s)

private theorem shape (m : ℕ) [NeZero m] (w : List Letter) (short : w.length < 4*m ∨ b ∉ w) :
    ∃ k, k ≤ 2*m ∧ 2*m ≤ k+w.length ∧ Shift (m := m) w k ∧ Regular m w k := by
  induction w with
  | nil =>
    refine ⟨2*m,le_rfl,by simp,fun j => ?_,Or.inl fun _ => rfl⟩
    rw [ite_eq_left j.isLt]
    rfl
  | cons l w ih =>
    rw [List.length_cons] at short
    obtain ⟨k,le,ge,move,reg⟩ := ih (by
      rcases short with len | free
      · exact Or.inl (by omega)
      · exact Or.inr fun h => free (List.mem_cons_of_mem l h))
    cases l with
    | c =>
      refine ⟨2*m,le_rfl,by omega,fun j => ?_,?_⟩
      · rw [ite_eq_left j.isLt]
        exact colF w (j.val:Fin m)
      · rcases reg with p | ⟨len,t⟩
        · exact Or.inl p
        · exact Or.inr ⟨by rw [List.length_cons]; omega,t⟩
    | a =>
      refine ⟨k-1,by omega,by rw [List.length_cons]; omega,fun j => ?_,?_⟩
      · change dst w (lift (CernyBlockClock.tick (.inr j))) =
          dst w (C ((if j.val < k-1 then (j.val:Fin m) else (j.val:Fin m)+1) + 1))
        by_cases h : j.val + 1 < 2*m
        · simp only [CernyBlockClock.tick,h,↓reduceDIte]
          rw [show lift (.inr ⟨j.val+1,h⟩) = D ⟨j.val+1,h⟩ from rfl,move]
          simp only [Nat.cast_add,Nat.cast_one]
          split_ifs <;> first | rfl | omega
        · have top : (j.val:Fin m)+1 = 0 := by
            rw [← Nat.cast_succ,show j.val.succ=2*m by omega,CernyBlockClock.cast_two]
          simp only [CernyBlockClock.tick,h,↓reduceDIte,ite_eq_right (by omega : ¬j.val<k-1),
            top,zero_add]
          rfl
      · rcases reg with p | ⟨len,r,s,t⟩
        · exact Or.inl fun f => (total_a w f).trans (p f)
        · exact Or.inr ⟨by rw [List.length_cons]; omega,r,s,fun f => by rw [total_a,t]⟩
    | b =>
      have len' := short.resolve_right (fun h => h List.mem_cons_self)
      refine ⟨2*m,le_rfl,by omega,fun j => ?_,?_⟩
      · rw [ite_eq_left j.isLt]
        rfl
      · by_cases p : 0 < k
        · have same : dst w (D (0:Fin (2*m))) = dst w (C 0) := by simpa [p] using move 0
          have eq (f : Fin m → ℕ) : total (b::w) f = total w f := by
            have bnd := total_b w f
            rw [same] at bnd
            omega
          rcases reg with yes | ⟨len,r,s,t⟩
          · exact Or.inl fun f => (eq f).trans (yes f)
          · exact Or.inr ⟨by rw [List.length_cons]; omega,r,s,fun f => by rw [eq,t]⟩
        · rcases reg with yes | ⟨len,_⟩
          · exact Or.inr ⟨by rw [List.length_cons]; omega,dst w (C 0),dst w (D 0),
              fun f => by rw [total_b,yes]⟩
          · omega

/-- When the index shifts by one mid-sum, only the difference of the endpoints remains. -/
private theorem telescope (f : ℕ → ℕ) (L k : ℕ) (le : k ≤ L) :
    (∑ j ∈ range L, if j < k then f j else f (j+1)) + f k = (∑ j ∈ range L, f j) + f L := by
  induction L with
  | zero => simp [show k = 0 by omega]
  | succ L ih =>
    by_cases same : k = L+1
    · subst k
      congr 1
      exact sum_congr rfl fun _ h => ite_eq_left (mem_range.mp h)
    · rw [sum_range_succ,sum_range_succ,ite_eq_right (by omega : ¬L<k)]
      have p := ih (by omega)
      omega

private theorem path_total {k : ℕ} {w : List Letter} (le : k ≤ 2*m) (shift : Shift (m := m) w k)
    (f : Fin m → ℕ) :
    (∑ j : Fin (2*m), f (dst w (D j))) + f (dst w (C (k:Fin m))) =
      2 * total w f + f (dst w (C 0)) := by
  let g (j : ℕ) := f (dst w (C (j:Fin m)))
  have same (j : Fin (2*m)) : f (dst w (D j)) =
      (if j.val < k then g j.val else g (j.val+1)) := by
    rw [shift]
    simp only [g,Nat.cast_add,Nat.cast_one]
    split <;> rfl
  simp_rw [same]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then g i else g (i+1)),telescope g _ k le]
  have one : ∑ i ∈ range m, g i = total w f := by
    rw [← Fin.sum_univ_eq_sum_range g]
    simp [g,total]
  have two : ∑ i ∈ range (2*m), g i = 2 * total w f := by
    rw [two_mul,sum_range_add,one,two_mul]
    have period (i : ℕ) : g (m+i) = g i := by simp [g]
    simp only [period,one]
  rw [two]
  simp [g]

def group (i : Fin m) : Finset (State m) := univ.filter (fun x => column x = i)
def load (w : List Letter) (i : Fin m) := (CernyTrace.pre M univ (group i) w).card
def changed (m : ℕ) [NeZero m] (w : List Letter) := univ.filter (fun i : Fin m => load w i ≠ 4)

private theorem load_eq (w : List Letter) (i : Fin m) :
    load w i = ∑ x : State m, if dst w x = i then 1 else 0 := by
  rw [sum_boole]
  rw [load,Nat.cast_id]
  congr 1
  ext x
  rw [mem_filter]
  simp [CernyTrace.pre,group,dst]

private theorem split_sum (w : List Letter) (f : Fin m → ℕ) :
    (∑ x : State m, f (dst w x)) =
      2*total w f + ∑ j : Fin (2*m), f (dst w (D j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change total w f + ((∑ i : Fin m, f (dst w (F i))) + _) = _
  simp_rw [colF]
  simp only [total,D,two_mul,add_assoc]

/-- Immediately before the first b, every column's count differs from 4 by at most one transfer. -/
theorem before (m : ℕ) [NeZero m] (u : List Letter) (free : b ∉ u) :
    ∃ p q : Fin m, ∀ f : Fin m → ℕ, (∑ x : State m, f (dst u x)) + f p =
      4 * ∑ i, f i + f q := by
  have perm (f : Fin m → ℕ) : total u f = ∑ i, f i := by
    induction u with
    | nil => rfl
    | cons l u ih =>
      simp only [List.mem_cons,not_or] at free
      cases l with
      | a => rw [total_a,ih free.2]
      | b => exact (free.1 rfl).elim
      | c => exact ih free.2
  obtain ⟨k,le,_,shift,_⟩ := shape m u (Or.inr free)
  refine ⟨dst u (C (k:Fin m)),dst u (C (0:Fin m)),fun f => ?_⟩
  rw [split_sum,add_assoc,path_total le shift,perm]
  omega

theorem four (w : List Letter) (short : w.length < 4*m) : (changed m w).card ≤ 4 := by
  obtain ⟨k,le,_,shift,reg⟩ := shape m w (Or.inl short)
  have pair : ∃ r s : Fin m, ∀ f : Fin m → ℕ, total w f + f r = (∑ i, f i) + f s := by
    rcases reg with p | ⟨_,t⟩
    · exact ⟨0,0,fun f => by rw [p]⟩
    · exact t
  obtain ⟨r,s,eq⟩ := pair
  let A := ({r,s,dst w (C (k:Fin m)),dst w (C (0:Fin m))} : Finset (Fin m))
  have sub : changed m w ⊆ A := by
    intro i hi
    by_contra out
    simp only [A,mem_insert,mem_singleton,not_or] at out
    let f (j : Fin m) : ℕ := if j = i then 1 else 0
    have c := eq f
    have b := path_total le shift f
    have l : load w i = 2*total w f + ∑ j : Fin (2*m), f (dst w (D j)) :=
      (load_eq w i).trans (split_sum w f)
    have e : ∑ j, f j = 1 := by simp [f]
    have fr : f r = 0 := ite_eq_right (Ne.symm out.1)
    have fs : f s = 0 := ite_eq_right (Ne.symm out.2.1)
    have fk : f (dst w (C (k:Fin m))) = 0 := ite_eq_right (Ne.symm out.2.2.1)
    have fz : f (dst w (C (0:Fin m))) = 0 := ite_eq_right (Ne.symm out.2.2.2)
    exact (mem_filter.mp hi).2 (by omega)
  refine (card_le_card sub).trans ?_
  unfold A
  exact le_trans (card_insert_le ..) (Nat.succ_le_succ (le_trans (card_insert_le ..)
    (Nat.succ_le_succ (le_trans (card_insert_le ..) (by simp)))))

theorem group_card (i : Fin m) : (group i).card = 4 := by
  let f (j : Fin m) : ℕ := if j = i then 1 else 0
  have shift : Shift (m := m) [] (2*m) := by
    intro j
    rw [ite_eq_left j.isLt]
    rfl
  have b := path_total le_rfl shift f
  rw [CernyBlockClock.cast_two] at b
  have l : load [] i = 2*total [] f + ∑ j : Fin (2*m), f (dst [] (D j)) :=
    (load_eq [] i).trans (split_sum [] f)
  have e : total [] f = 1 := by
    change ∑ j, f j = 1
    simp [f]
  have h : load [] i = (group i).card := by
    unfold load
    congr 1
    ext x
    rw [CernyTrace.pre,mem_filter]
    simp
  omega

private theorem only_joined (w : List Letter) (short : w.length < 4*m) :
    ((changed m w).card:ℝ) ≤ 4*joined m w := by
  classical
  unfold joined
  split
  · rw [mul_one]
    exact_mod_cast four w short
  · next idle =>
    obtain ⟨quiet,_⟩ := (silent (m := m) w).resolve_right idle
    have eq (x : State m) : dst w x = column x := by
      have t : column (tag x) = column x := by cases x <;> rfl
      have p (y : State m) : column (tag y) = column y := by cases y <;> rfl
      rw [dst,← p ((M).evalFrom x w)]
      have e := quiet x
      rw [DFA.evalFrom_of_append] at e
      exact (congrArg column e).trans t
    have none : changed m w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      apply (mem_filter.mp h).2
      rw [load_eq]
      simp_rw [eq]
      rw [sum_boole]
      exact_mod_cast group_card i
    simp [none]

variable {U V P : Mix Letter}

/-- Guaranteeing probability 1/(4m) for every column forces C and F to merge across all columns
    with probability at least 1/16. -/
theorem frequent (hm : 8 ≤ m) (short : Short U (4*m-1)) (det : Detects M 4 U) :
    1 ≤ 16 * U.mean (joined m) := by
  let see (i : Fin m) (w : List Letter) : ℝ := if load w i ≠ 4 then 1 else 0
  have hit (i : Fin m) : 1/(4*(m:ℝ)) ≤ U.mean (see i) := by
    have out : ∃ x, x ∉ group i := by
      by_contra! h
      have sub : (univ : Finset (State m)) ⊆ group i := fun x _ => h x
      have sz := card_le_card sub
      rw [card_univ,order,group_card] at sz
      omega
    have d := det (group i) (card_pos.mp (by rw [group_card]; decide)) out (group_card i).le
    rw [order] at d
    simpa only [Nat.cast_mul,Nat.cast_ofNat,group_card,see,load] using! d
  have low := sum_le_sum (s := univ) (fun i _ => hit i)
  rw [Mix.sum U univ see,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  have up : U.mean (fun w => ∑ i, see i w) ≤ U.mean (fun w => 4*joined m w) := by
    apply sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ (U.pos w hw)
    simp only [see,sum_boole]
    exact only_joined w (by have := short w hw; omega)
  rw [Mix.mul] at up
  have c : (m:ℝ) * (1/(4*(m:ℝ))) = 1/4 := by field_simp
  rw [c] at low
  linarith only [low,up]

theorem correction (hm : 8 ≤ m) (short : Short U (4*m-1)) (det : Detects M 4 U)
    (j : Joint U V P) (bias : 168 * error M P ≤ 1) :
    (m:ℝ)^2 ≤ 24*(U.length + V.length) := by
  have active : 1 ≤ 16 * P.mean (joined m) := by
    refine (frequent hm short det).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [j]
    exact (V.const _).symm.le.trans (V.mono fun v => U.mono (fun u => stays m u v))
  have charge := CernyBlockLaw.charge M P 6 [c]
  norm_num at charge
  have lo : -1 ≤ 24*P.mean (drift M 6 [c]) := by linarith only [charge,bias]
  have hi := P.mono (f := fun w => 2*(m:ℝ)*drift M 6 [c] w + 3*(m:ℝ)^2*joined m w)
      (g := fun w => 4*(w.length:ℝ)) (joined_price hm)
  rw [Mix.add,Mix.mul,Mix.mul,Mix.mul] at hi
  rw [← j.time]
  unfold Mix.length
  have big : (8:ℝ) ≤ m := by exact_mod_cast hm
  have pos := Nat.cast_nonneg (α := ℝ) m
  linarith only [hi,mul_le_mul_of_nonneg_left active (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left lo pos,mul_le_mul_of_nonneg_left big pos,pos]

end CernyBlockColumns
