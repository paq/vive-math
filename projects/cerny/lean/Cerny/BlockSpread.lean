module

public import Cerny.BlockColumns
import Mathlib.Tactic.FieldSimp

/-!
# Common distribution containing no reset words

In the 4m-state example, we halt early the operation that collects column indices at 0.
When m = 4(r+d), words leaving at least r+1 states suffice to preserve the average.
-/

@[expose] public section

namespace CernyBlockSpread

open Finset CernyRanks CernyBlockFlow CernyBlockFlow.Letter CernyBlockColumns
open CernyOverlay CernyRandomBlocks CernyBlockDrift CernyBlockLaw
open scoped Fin.NatCast

abbrev Target := CernyBlockClock.State

variable {m r : ℕ} [NeZero m]
local notation "M" => machine m

def finish : Target m → List Letter
  | .inl i => (CernyBlockClock.rot i.val).map embed ++ [c]
  | .inr t => (CernyBlockClock.rot t.val).map embed

def word (r : ℕ) (y : Target m) :=
  b :: ((CernyBlockClock.drain m (m-r-1) ++ [CernyBlockClock.Letter.b]).map embed ++ finish y)

private theorem tail0 (y : Target m) :
    (M).evalFrom (lift (CernyBlockClock.rep 0)) (finish y) = Sum.inr y := by
  cases y with
  | inl i =>
    rw [finish,DFA.evalFrom_of_append,old,CernyBlockClock.path (by omega)]
    change F (i.val:Fin m) = F i
    rw [CernyBlockClock.cast_val]
  | inr t =>
    rw [finish,old,CernyBlockClock.path t.isLt]
    rfl

private theorem tailC (y : Target m) (i : Fin m) (nz : i ≠ 0) :
    (M).evalFrom (lift (CernyBlockClock.rep i)) (finish y) = C (i + CernyBlockClock.col y) := by
  have e : CernyBlockClock.rep i = .inl i := by simp [CernyBlockClock.rep,nz]
  rw [e]
  cases y with
  | inl j =>
    rw [finish,DFA.evalFrom_of_append,old,CernyBlockClock.cycle,CernyBlockClock.cast_val]
    rfl
  | inr t =>
    rw [finish,old,CernyBlockClock.cycle]
    rfl

def endAt (r : ℕ) (y : Target m) (i : Fin m) : State m :=
  if i.val < m-r then .inr y else C (((i.val-(m-r)+1:ℕ):Fin m) + CernyBlockClock.col y)

theorem action (lt : r < m) (y : Target m) (x : State m) :
    (M).evalFrom x (word r y) = endAt r y (column x) := by
  rw [word,DFA.evalFrom_cons,DFA.evalFrom_of_append]
  change (M).evalFrom ((M).evalFrom (lift (CernyBlockClock.rep (column x))) _) _ = _
  rw [old,CernyBlockClock.after]
  let i := CernyBlockClock.act (CernyBlockClock.drain m (m-r-1)) (column x)
  have step : i.val = (column x).val - (m-r-1) := CernyBlockClock.drain_val _ _
  change (M).evalFrom (lift (CernyBlockClock.rep i)) _ = _
  unfold endAt
  split
  · next h =>
    rw [show i = 0 from Fin.ext (by rw [Fin.val_zero]; omega),tail0]
  · next h =>
    have nz : i ≠ 0 := fun eq => by rw [eq,Fin.val_zero] at step; omega
    rw [tailC y i nz,show (column x).val-(m-r)+1 = i.val by omega,CernyBlockClock.cast_val]

omit [NeZero m] in
theorem time (lt : r < m) (y : Target m) : (word r y).length ≤ 3*m^2 := by
  have d (k : ℕ) : (CernyBlockClock.drain m k).length = 3*m*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [CernyBlockClock.drain,CernyBlockClock.rot,List.length_append,
        List.length_replicate,List.length_cons,ih,Nat.mul_succ]
      omega
  have l : (finish y).length < 2*m := by
    cases y <;> simp [finish,CernyBlockClock.rot]
    omega
  simp only [word,List.length_cons,List.length_append,List.length_map,d,List.length_nil]
  have up := Nat.mul_le_mul_left (3*m) (by omega : m-r-1+1 ≤ m)
  rw [Nat.mul_succ,mul_assoc 3 m m,← sq] at up
  omega

def count (B : Finset (State m)) (w : List Letter) := (CernyTrace.pre M univ B w).card

def lights (B : Finset (State m)) (r : ℕ) (y : Target m) :=
  ∑ j ∈ range r, if C (((j+1:ℕ):Fin m) + CernyBlockClock.col y) ∈ B then 1 else 0

theorem count_eq (lt : r < m) (B : Finset (State m)) (y : Target m) :
    count B (word r y) = 4*((m-r)*(if Sum.inr y ∈ B then 1 else 0) + lights B r y) := by
  let f (i : Fin m) := if endAt r y i ∈ B then 1 else (0:ℕ)
  have eq : count B (word r y) = ∑ x : State m, f (column x) := by
    rw [count,CernyTrace.pre,card_filter]
    exact sum_congr rfl fun x _ => by rw [action lt]
  rw [eq,← sum_fiberwise univ column]
  have row (j : Fin m) : ∑ x ∈ univ with column x = j, f (column x) = 4*f j := by
    calc
      _ = ∑ _x ∈ group j, f j := sum_congr rfl fun _ h => congrArg f (mem_filter.mp h).2
      _ = _ := by rw [sum_const,group_card,smul_eq_mul]
  simp_rw [row]
  rw [← mul_sum]
  congr 1
  let g (j : ℕ) := if (if j < m-r then (Sum.inr y : State m)
    else C (((j-(m-r)+1:ℕ):Fin m) + CernyBlockClock.col y)) ∈ B then 1 else (0:ℕ)
  change (∑ i : Fin m, g i.val) = _
  rw [Fin.sum_univ_eq_sum_range g]
  have split : ∑ i ∈ range m, g i =
      (∑ i ∈ range (m-r), g i) + ∑ j ∈ range r, g (m-r+j) := by
    rw [← sum_range_add,Nat.sub_add_cancel lt.le]
  rw [split]
  congr 1
  · calc
      _ = ∑ _i ∈ range (m-r), if Sum.inr y ∈ B then 1 else (0:ℕ) :=
        sum_congr rfl fun i h => by simp [g,mem_range.mp h]
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  · exact sum_congr rfl fun j _ => by simp [g]

def leftCount (B : Finset (State m)) : ℕ := ∑ i : Fin m, if C i ∈ B then 1 else 0

def rightCount (B : Finset (State m)) : ℕ := ∑ y : Target m, if Sum.inr y ∈ B then 1 else 0

omit [NeZero m] in
theorem parts (B : Finset (State m)) : leftCount B + rightCount B = B.card := by
  calc
    _ = ∑ x : State m, if x ∈ B then 1 else 0 :=
      (Fintype.sum_sum_type (fun x : State m => if x ∈ B then 1 else (0:ℕ))).symm
    _ = _ := by rw [sum_boole]; simp

private theorem triple (f : Fin m → ℕ) :
    ∑ y : Target m, f (CernyBlockClock.col y) = 3*∑ i, f i := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin m, f i) + (∑ j : Fin (2*m), f (j.val:Fin m)) = _
  let g (j : ℕ) := f (j:Fin m)
  have e : ∑ j ∈ range m, g j = ∑ i, f i := by rw [← Fin.sum_univ_eq_sum_range g]; simp [g]
  have p (j : ℕ) : g (m+j) = g j := by simp [g]
  rw [Fin.sum_univ_eq_sum_range g,two_mul,sum_range_add]
  simp_rw [p,e]
  omega

theorem lights_sum (B : Finset (State m)) (r : ℕ) :
    ∑ y : Target m, lights B r y = 3*r*leftCount B := by
  unfold lights
  rw [sum_comm]
  have each (j : ℕ) : (∑ y : Target m,
      if C (((j+1:ℕ):Fin m) + CernyBlockClock.col y) ∈ B then 1 else (0:ℕ)) = 3*leftCount B := by
    rw [triple (fun i => if C (((j+1:ℕ):Fin m)+i) ∈ B then 1 else (0:ℕ))]
    exact congrArg (3*·) (Equiv.sum_comp (Equiv.addLeft ((j+1:ℕ):Fin m))
      (fun i => if C i ∈ B then 1 else (0:ℕ)))
  simp_rw [each]
  rw [sum_const,card_range,smul_eq_mul]
  ring

theorem count_sum (lt : r < m) (B : Finset (State m)) :
    ∑ y : Target m, count B (word r y) =
      4*((m-r)*rightCount B + 3*r*leftCount B) := by
  simp_rw [count_eq lt]
  rw [← mul_sum,sum_add_distrib,← mul_sum,lights_sum]
  rfl

variable {d : ℕ}

theorem balanced_count (eq : m = 4*(r+d)) (B : Finset (State m)) :
    (∑ y : Target m, count B (word r y)) + (∑ y : Target m, count B (word (r+2*d) y)) =
      6*m*B.card := by
  have pos := NeZero.pos m
  rw [count_sum (by omega : r < m),count_sum (by omega : r+2*d < m),
    show m-r = 3*r+4*d by omega, show m-(r+2*d) = 3*r+2*d by omega, ← parts B]
  rw [show 6*m = 24*(r+d) by omega]
  ring

def equal (r : ℕ) (B : Finset (State m)) :=
  univ.filter fun y : Target m => count B (word r y) = B.card

private theorem little (eq : m = 4*(r+d)) {B : Finset (State m)} (pos : 0 < B.card)
    (small : B.card ≤ 2*m) : (equal r B).card ≤ 12*r := by
  have mp := NeZero.pos m
  have each (y : Target m) (h : y ∈ equal r B) : B.card ≤ 4*lights B r y := by
    have same := (mem_filter.mp h).2
    rw [count_eq (by omega : r < m)] at same
    split at same <;> simp only [mul_one,mul_zero,zero_add] at same <;> omega
  have bound := (sum_le_sum each).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const,smul_eq_mul,← mul_sum,lights_sum] at bound
  have le : leftCount B ≤ B.card := by have := parts B; omega
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ 4*(3*r*leftCount B) := bound
    _ = 12*r*leftCount B := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

theorem most (eq : m = 4*(r+d)) (B : Finset (State m)) (non : B.Nonempty) (out : ∃ q, q ∉ B) :
    (equal r B).card ≤ 12*r := by
  by_cases small : B.card ≤ 2*m
  · exact little eq (card_pos.mpr non) small
  have sz : (Bᶜ).card + B.card = 4*m := by rw [card_compl_add_card,order]
  have pos : 0 < (Bᶜ).card := card_pos.mpr (by simpa [Finset.Nonempty] using out)
  have rev : equal r B = equal r Bᶜ := by
    ext y
    have pair (w : List Letter) : count Bᶜ w + count B w = 4*m := by
      have comp : CernyTrace.pre M univ Bᶜ w = (CernyTrace.pre M univ B w)ᶜ := by
        ext x; simp [CernyTrace.pre]
      rw [count,count,comp,card_compl_add_card,order]
    simp only [equal,mem_filter,mem_univ,true_and]
    have := pair (word r y)
    omega
  rw [rev]
  exact little eq pos (by omega)

theorem rank_bound (lt : r < m) (y : Target m) :
    r+1 ≤ (states M (word r y)).card := by
  let g (j : Fin r) := C (((j.val+1:ℕ):Fin m) + CernyBlockClock.col y)
  have inj : Function.Injective g := by
    intro i j eq
    have t := add_right_cancel (Sum.inl.inj eq)
    have e := congrArg Fin.val t
    rw [Fin.val_cast_of_lt (by omega), Fin.val_cast_of_lt (by omega)] at e
    exact Fin.ext (by omega)
  have sub : insert (Sum.inr y) (univ.image g) ⊆ states M (word r y) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine mem_image.mpr ⟨C 0,mem_univ _,?_⟩
      rw [action lt]
      exact ite_eq_left (show (0:Fin m).val < m-r by rw [Fin.val_zero]; omega)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      let i : Fin m := ⟨m-r+j.val,by omega⟩
      refine mem_image.mpr ⟨C i,mem_univ _,?_⟩
      rw [action lt]
      change endAt r y i = g j
      simp [endAt,i,g]
  have no : Sum.inr y ∉ univ.image g := by simp [g,C]
  simpa [card_insert_of_notMem no,card_image_of_injective _ inj] using card_le_card sub

private def sample (r d : ℕ) : Option (Bool × Target m) → List Letter
  | none => []
  | some (false,y) => word r y
  | some (true,y) => word (r+2*d) y

private theorem mix (m : ℕ) [NeZero m] (r : ℕ) (hd : 0 < d) :
    ∃ P : Mix Letter, P.words = (univ : Finset (Option (Bool × Target m))).image (sample r d) ∧
    ∀ f : List Letter → ℝ, P.mean f = (1-1/(8*(d:ℝ)))*f [] +
      (1/(48*(d:ℝ)*m))*((∑ y : Target m, f (word r y))+(∑ y : Target m, f (word (r+2*d) y))) := by
  classical
  let I := Option (Bool × Target m)
  let draw : I → List Letter := sample r d
  let p (i : I) : ℝ := if i = none then 1-1/(8*(d:ℝ)) else 1/(48*(d:ℝ)*m)
  let prob (w : List Letter) := ∑ i : I with draw i = w, p i
  let W := univ.image draw
  have maps : ∀ i ∈ univ, draw i ∈ W := fun i h => mem_image_of_mem _ h
  have ev (f : List Letter → ℝ) : ∑ w ∈ W, prob w * f w =
      (1-1/(8*(d:ℝ)))*f [] +
      (1/(48*(d:ℝ)*m))*((∑ y : Target m, f (word r y))+(∑ y : Target m, f (word (r+2*d) y))) := by
    calc
      _ = ∑ i : I, p i * f (draw i) := by
        rw [← sum_fiberwise_of_maps_to maps]
        refine sum_congr rfl fun w _ => ?_
        unfold prob
        rw [sum_mul]
        exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]
      _ = _ := by
        simp only [I,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,p,draw,sample,
          ↓reduceIte,reduceCtorEq,← mul_sum]
        ring
  have mass : ∑ w ∈ W, prob w = 1 := by
    have h := ev (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,card_univ,CernyBlockClock.size,Nat.cast_mul,
      Nat.cast_ofNat] at h
    rw [h]
    have mp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    field_simp
    ring
  refine ⟨⟨W,prob,?_,mass⟩,rfl,ev⟩
  intro w _
  apply sum_nonneg
  intro i _
  unfold p
  split
  · have big : (1:ℝ) ≤ 8*(d:ℝ) := by exact_mod_cast (show 1 ≤ 8*d by omega)
    exact sub_nonneg.mpr (by rw [div_le_iff₀ (by positivity),one_mul]; exact big)
  · positivity

private theorem idle (B : Finset (State m)) : count B [] = B.card := by
  unfold count
  congr 1
  ext x
  rw [CernyTrace.mem_pre, DFA.evalFrom_nil, and_iff_right (mem_univ x)]

/-- Every sampled word leaves at least m/4−d+1 states,
yet preserves the average inflow and detects every nonempty proper subset with uniform probability. -/
theorem partial_law (hm : m = 4*(r+d)) (hd : 0 < d) :
    ∃ P : Mix Letter, Balanced M P ∧ Detects M (4*m) P ∧ 8*(d:ℝ)*P.length ≤ 3*(m:ℝ)^2 ∧
      ∀ w ∈ P.words, r+1 ≤ (states M w).card := by
  have mp := NeZero.pos m
  have l1 : r < m := by omega
  have l3 : r+2*d < m := by omega
  have pos : (0:ℝ) < m := by positivity
  obtain ⟨P,W,ev⟩ := mix m r hd
  refine ⟨P,?_,?_,?_,?_⟩
  · intro q
    have e (w : List Letter) : size M w q = count {q} w := by
      unfold size count
      congr 1
      ext x
      simp [CernyProfile.mem_fiber,CernyTrace.pre]
    have sumN := balanced_count hm {q}
    rw [card_singleton,mul_one] at sumN
    have s : (∑ y : Target m, (count {q} (word r y):ℝ)) +
        (∑ y : Target m, (count {q} (word (r+2*d) y):ℝ)) = 6*(m:ℝ) := by exact_mod_cast sumN
    rw [incoming,ev]
    simp only [e,idle,card_singleton,Nat.cast_one,s]
    field_simp
    ring
  · rintro B non out _
    have lo := most hm B non out
    let see (w : List Letter) : ℝ := if count B w ≠ B.card then 1 else 0
    have score : (∑ y : Target m, see (word r y)) = (((equal r B)ᶜ).card:ℝ) := by
      simp only [see,sum_boole]
      congr 2
      ext y
      simp [equal]
    have rev := card_compl_add_card (equal r B)
    rw [CernyBlockClock.size] at rev
    have lower : 12*(d:ℝ) ≤ ∑ y : Target m, see (word r y) := by
      rw [score]
      exact_mod_cast (show 12*d ≤ ((equal r B)ᶜ).card by omega)
    have up : 0 ≤ ∑ y : Target m, see (word (r+2*d) y) :=
      sum_nonneg fun _ _ => by unfold see; split <;> norm_num
    have nil : see [] = 0 := by simp [see,idle]
    change 1/(Fintype.card (State m):ℝ) ≤ P.mean see
    rw [order,ev,nil,mul_zero,zero_add,one_div,one_div,← div_eq_inv_mul,← one_div]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left lower pos.le,mul_nonneg pos.le up]
  · have times {s : ℕ} (l : s < m) :
        (∑ y : Target m, ((word s y).length:ℝ)) ≤ 3*(m:ℝ)*(3*m^2) := by
      have t := sum_le_sum (s:=univ) (fun y _ => time l y)
      rw [sum_const,card_univ,CernyBlockClock.size,smul_eq_mul] at t
      exact_mod_cast t
    rw [Mix.length,ev,List.length_nil,Nat.cast_zero,mul_zero,zero_add,one_div,
      ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (times l1) (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left (times l3) (Nat.cast_nonneg (α := ℝ) d)]
  · intro w hw
    rw [W] at hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rcases i with _ | ⟨b',y⟩
    · simp [sample,states,CernyRanks.run]
      omega
    · cases b'
      · exact rank_bound l1 y
      · exact Nat.le_trans (by omega : r+1 ≤ r+2*d+1) (rank_bound l3 y)

end CernyBlockSpread
