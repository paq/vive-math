module

public import Cerny.BlockClock
import Mathlib.Tactic.FieldSimp

/-!
# Distribution randomizing only the final rotation

When 2r ≤ m, we merge pairs of states r times and distribute the 2r collapsed columns
evenly via the final rotation. Every word in the support has length at most 2mr + O(m).
-/

@[expose] public section

namespace CernyBlockClock

open Finset CernyRanks CernyRandomBlocks CernyBlockGame CernyScale CernyOverlay Letter
open scoped Fin.NatCast

variable {m r : ℕ} [NeZero m]

local notation "M" => machine m

def burst (m : ℕ) : ℕ → ℕ → List Letter
  | 0, _ => []
  | t+1, k => (if t = 0 then [] else burst m t 2 ++ [b]) ++ rot (2*m+k)

theorem burst_len (m r k : ℕ) (h : 0 < r) :
    (burst m r k).length + 3 = (2*m+3)*r + k := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    by_cases e : r = 0
    · simp [e,burst,rot]; omega
    · simp only [burst,e,ite_false,List.length_append,List.length_singleton,
        rot,List.length_replicate,Nat.mul_succ]
      have := ih 2 (by omega)
      omega

theorem burst_act (t k : ℕ) (i : Fin m) :
    act (burst m (t+1) k) i =
      (if act (burst m t 2) i = 0 then 1 else act (burst m t 2) i) + k := by
  have shift (j : Fin m) : act (rot (2*m+k)) j = (if j = 0 then 1 else j) + k := by
    rw [action,Nat.cast_add,cast_two,zero_add]
    simp
  by_cases h : t = 0
  · subst t
    change act (rot (2*m+k)) i = (if act [] i = 0 then 1 else act [] i) + (k:Fin m)
    rw [shift]
    simp [act]
  · rw [burst,ite_eq_right h,List.append_assoc,List.singleton_append,join,shift]

def count (w : List Letter) (j : Fin m) :=
  (univ.filter (fun i => act w i = j)).card

theorem load_eq (w : List Letter) (j : Fin m) :
    load M [b] w [b] (rep j) = count w j := by
  rw [load,base,filter_image,card_image_of_injective _ inj]
  simp only [after,inj.eq_iff,count]

private theorem shift {j : Fin m} (fit : 2*(r+1) ≤ m) :
    (j - ((2:ℕ):Fin m)).val < 2*r ↔ 2 ≤ j.val ∧ j.val < 2*(r+1) := by
  let u := if 2 ≤ j.val then j.val - 2 else m + j.val - 2
  have hu : u < m := by unfold u; split <;> omega
  have he : (u:Fin m) = j - ((2:ℕ):Fin m) := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add]
    unfold u
    split
    · rw [Nat.sub_add_cancel (by omega),cast_val]
    · rw [Nat.sub_add_cancel (by omega),Nat.cast_add,Fin.natCast_self,zero_add,cast_val]
  rw [← he,Fin.val_cast_of_lt hu]
  unfold u
  split <;> omega

private theorem both {w : List Letter} (ne : (0:Fin m) ≠ 1)
    (left : count w (0:Fin m) = 1) (right : count w (1:Fin m) = 1) :
    2 ≤ (univ.filter (fun i => act w i = (0:Fin m) ∨ act w i = (1:Fin m))).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (fun i => act w i = (0:Fin m))).card by
    change 0 < count w (0:Fin m)
    omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.filter (fun i => act w i = (1:Fin m))).card by
    change 0 < count w (1:Fin m)
    omega)
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  apply one_lt_card.mpr
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl a⟩,j,mem_filter.mpr ⟨mem_univ _,Or.inr b⟩,
    fun e => ne (a.symm.trans ((congrArg (act w) e).trans b))⟩

/-- Up to the final rotation, only the first 2r columns collapse. -/
theorem pattern (fit : 2*r ≤ m) (k : ℕ) (j : Fin m) :
    count (burst m r k) (j+(k:Fin m)) ≠ 1 ↔ j.val < 2*r := by
  induction r generalizing k j with
  | zero => simp [count,burst,act,card_filter]
  | succ r ih =>
    have prev (u : Fin m) :
        count (burst m r 2) u ≠ 1 ↔ 2 ≤ u.val ∧ u.val < 2*(r+1) := by
      have e := ih (by omega) 2 (u - ((2:ℕ):Fin m))
      rw [sub_add_cancel,shift fit] at e
      exact e
    have one : (1:Fin m).val = 1 := by
      change 1 % m = 1
      exact Nat.mod_eq_of_lt (by omega)
    have ne : (0:Fin m) ≠ 1 := by
      intro e
      rw [← e,Fin.val_zero] at one
      omega
    have clean (i : Fin m) (h : i.val < 2) : count (burst m r 2) i = 1 := by
      by_contra e
      exact (not_le.mpr h) ((prev i).mp e).1
    have eq : count (burst m (r+1) k) (j+(k:Fin m)) =
        (univ.filter (fun i => (if act (burst m r 2) i = 0 then 1 else act (burst m r 2) i) = j)).card := by
      simp only [count,burst_act,add_left_inj]
    rw [eq]
    by_cases h : j = 0
    · subst j
      simp [ite_eq_iff,ne.symm]
    by_cases h' : j = 1
    · subst j
      have ge := both ne (clean 0 (by simp)) (clean 1 (by omega))
      have same (i : Fin m) :
          ((if act (burst m r 2) i = 0 then 1 else act (burst m r 2) i) = (1:Fin m)) ↔
          act (burst m r 2) i = 0 ∨ act (burst m r 2) i = 1 := by
        by_cases t : act (burst m r 2) i = 0 <;> simp [t]
      simp_rw [same]
      omega
    have two : 2 ≤ j.val := by
      by_contra! e
      have eq : j.val = (0:Fin m).val ∨ j.val = (1:Fin m).val := by
        rw [Fin.val_zero]; omega
      exact eq.elim (fun a => h (Fin.ext a)) (fun a => h' (Fin.ext a))
    have same (i : Fin m) :
        ((if act (burst m r 2) i = 0 then 1 else act (burst m r 2) i) = j) ↔
          act (burst m r 2) i = j := by
      split
      · next z => simp [Ne.symm h',z,Ne.symm h]
      · rfl
    simp_rw [same]
    exact (prev j).trans (and_iff_right two)

private theorem average (fit : 2*r ≤ m) (j : Fin m) :
    (∑ k : Fin m, hit M [b] (burst m r k.val) (rep j)) = ((2*r:ℕ):ℝ) := by
  let f (i : ℕ) : ℝ := if i < 2*r then 1 else 0
  have term (k : Fin m) : hit M [b] (burst m r k.val) (rep j) =
      f ((Equiv.subLeft j) k).val := by
    have e := pattern fit k.val (j-k)
    rw [cast_val,sub_add_cancel] at e
    have mem : rep j ∈ states M [b] := by rw [base]; exact mem_image_of_mem _ (mem_univ j)
    simp only [hit,broken,mem_filter,mem,true_and,load_eq,e]
    rfl
  simp_rw [term]
  rw [Equiv.sum_comp (Equiv.subLeft j) (fun x => f x.val),Fin.sum_univ_eq_sum_range f]
  have keep : (range m).filter (fun i => i < 2*r) = range (2*r) := by
    ext i; simp only [mem_filter,mem_range]; omega
  unfold f
  rw [sum_boole,keep,card_range]

/-- Maps a uniformly chosen index to a word; multiple indices may yield the same word. -/
theorem uniform {α : Type*} [DecidableEq α] (draw : Fin m → List α) :
    ∃ P : Mix α, P.words = univ.image draw ∧
      ∀ f, P.mean f = (∑ i, f (draw i)) / (m:ℝ) := by
  classical
  let W := univ.image draw
  let p (w : List α) : ℝ := ((univ.filter (fun i => draw i = w)).card:ℝ) / m
  have eval (f : List α → ℝ) : (∑ w ∈ W, p w * f w) = (∑ i, f (draw i)) / (m:ℝ) := by
    have maps : ∀ i ∈ univ, draw i ∈ W := fun i h => mem_image_of_mem _ h
    rw [← sum_fiberwise_of_maps_to maps (fun i => f (draw i)),sum_div]
    refine sum_congr rfl fun w _ => ?_
    have eq : (∑ i : Fin m with draw i = w, f (draw i)) = ∑ i : Fin m with draw i = w, f w :=
      sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
    rw [eq,sum_const,nsmul_eq_mul]
    unfold p
    rw [div_mul_eq_mul_div]
  have mass : ∑ w ∈ W, p w = 1 := by
    have nz : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simpa [nz] using eval (fun _ => 1)
  exact ⟨⟨W,p,fun w _ => by unfold p; positivity,mass⟩,rfl,eval⟩

/-- Upper-bounds the length of every word in the support. -/
theorem attain (hr : 0 < r) (fit : 2*r ≤ m) :
    ∃ P : Mix Letter, Short P ((2*m+3)*r+m-4) ∧
      ∀ p ∈ states M [b], (P.mean fun w => hit M [b] w p) = 2*(r:ℝ)/m := by
  obtain ⟨P,words,ev⟩ := uniform (fun k : Fin m => burst m r k.val)
  refine ⟨P,?_,?_⟩
  · intro w hw
    rw [words] at hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    have e := burst_len m r k.val hr
    omega
  · intro p hp
    rw [base] at hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    rw [ev,average fit]
    norm_cast

/-- The optimal uniform lower bound in n steps equals 2/m. -/
theorem optimum_at_n (h : 2 ≤ m) {d : ℝ} :
    Admits M [b] (Fintype.card (State m)) d ↔ d ≤ 2/(m:ℝ) := by
  rw [size]
  constructor
  · rintro ⟨P,l,c⟩
    have lo := c.total
    rw [rank] at lo
    obtain ⟨w,hw,big⟩ := extract lo
    exact (le_div_iff₀ (by positivity)).mpr (big.trans (by exact_mod_cast at_n w (l w hw)))
  · intro le
    obtain ⟨P,bnd,good⟩ := attain (r := 1) (by omega) h
    refine ⟨P,fun w hw => (bnd w hw).trans (by omega),fun p hp => ?_⟩
    rw [good p hp,Nat.cast_one,mul_one]
    exact le

end CernyBlockClock
