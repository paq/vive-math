module

public import Cerny.Sperner
public import Cerny.FixedReduction

/-!
# Restricting a preimage antichain to an intermediate image

Consider preimages restricted to X = Qv. A strict inclusion on X pulls back
under v to a strict inclusion. When a preimage is a singleton, merging that point
is forbidden. On the other hand, if only singletons and pairs occur,
a constant-sum weight can be constructed.
-/

@[expose] public section

namespace CernyTrace

open Finset CernyProfile CernyRanks CernyReturn CernyThreshold
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {X B : Finset Q} {T h : ℕ} {v w u : List α} {q : Q}

def pre (M : DFA α Q) (X B : Finset Q) (u : List α) :=
  X.filter fun x => M.evalFrom x u ∈ B

omit [Fintype Q] in
@[simp] theorem mem_pre {x : Q} :
    x ∈ pre M X B u ↔ x ∈ X ∧ M.evalFrom x u ∈ B := mem_filter

def Free (M : DFA α Q) (X B : Finset Q) (h : ℕ) : Prop :=
  ∀ u z : List α, u.length ≤ h → z.length ≤ h →
    pre M X B u ⊆ pre M X B z → pre M X B u = pre M X B z

theorem restrict (anti : AntichainAt M T w q) (len : v.length+h ≤ T) :
    Free M (states M v) (fiber M w q) h := by
  intro l r hl hr inc
  have cut (x : Q) (u : List α) :
      x ∈ fiber M ((v++u)++w) q ↔ M.evalFrom x v ∈ pre M (states M v) (fiber M w q) u := by
    rw [mem_fiber,mem_pre,mem_fiber,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact ⟨fun e => ⟨mem_image_of_mem _ (mem_univ x),e⟩,And.right⟩
  have eq := anti (v++l) (v++r) (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
    (fun x hx => (cut x r).mpr (inc ((cut x l).mp hx)))
  apply Subset.antisymm inc
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_pre.mp hy).1
  exact (cut x l).mp (by rw [eq]; exact (cut x r).mpr hy)

private theorem move (sc : ∀ x y, ∃ u, M.evalFrom x u = y) (x y : Q) :
    ∃ u : List α, u.length < Fintype.card Q ∧ M.evalFrom x u = y := by
  obtain ⟨w,hw⟩ := sc x y
  obtain ⟨a,ha,hit⟩ := short_detect M {x} id (fun z => if z = y then 1 else 0)
    ⟨w, by simp [hw]⟩
  exact ⟨a,ha,by simpa using hit⟩

theorem Free.nonempty (f : Free M X B h) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (nx : X.Nonempty) (nb : B.Nonempty) (room : Fintype.card Q ≤ h+1) (len : u.length ≤ h) :
    (pre M X B u).Nonempty := by
  obtain ⟨x,hx⟩ := nx
  obtain ⟨y,hy⟩ := nb
  obtain ⟨a,ha,e⟩ := move sc x y
  by_contra empty
  have eq := f u a len (by omega) (fun z hz => (empty ⟨z,hz⟩).elim)
  exact empty ⟨x,by rw [eq]; exact mem_pre.mpr ⟨hx,e.symm ▸ hy⟩⟩

/-- A word merging an entire preimage cannot simultaneously merge an outside point into it. -/
theorem Free.separate (f : Free M X B h) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (nb : B.Nonempty) (len : u.length ≤ h) (z : List α)
    (room : z.length+Fintype.card Q ≤ h+1) {x : Q} (hx : x ∈ X)
    (hit : ∀ y ∈ pre M X B u, M.evalFrom y z = M.evalFrom x z) :
    x ∈ pre M X B u := by
  obtain ⟨p,hp⟩ := nb
  obtain ⟨a,ha,eq⟩ := move sc (M.evalFrom x z) p
  have inc : pre M X B u ⊆ pre M X B (z++a) := by
    intro y hy
    refine mem_pre.mpr ⟨(mem_pre.mp hy).1,?_⟩
    rwa [DFA.evalFrom_of_append,hit y hy,eq]
  rw [f u _ len (by rw [List.length_append]; omega) inc]
  exact mem_pre.mpr ⟨hx,by rwa [DFA.evalFrom_of_append,eq]⟩

theorem Free.isolated (f : Free M X B h) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (nb : B.Nonempty) (len : u.length ≤ h) (room : T + Fintype.card Q ≤ h+1)
    {p x : Q} (one : pre M X B u = {p}) (hx : x ∈ X) (hit : Merges M T p x) :
    x = p := by
  obtain ⟨z,hz,eq⟩ := hit
  have mem := f.separate sc nb len z (by omega) hx (by simpa [one] using eq)
  simpa [one] using mem

/-- Take a shortest word for which a weighted sum first differs from the prescribed value.
    Add one extra coordinate for the constant term. -/
theorem detect (M : DFA α Q) (X B : Finset Q) (a : Q → ℚ) (c : ℚ)
    (hit : ∃ u, ∑ x ∈ pre M X B u, a x ≠ c) :
    ∃ u, u.length ≤ Fintype.card Q ∧ ∑ x ∈ pre M X B u, a x ≠ c := by
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ ∑ x ∈ pre M X B w, a x ≠ c
  have hp : ∃ k, P k := by
    obtain ⟨u,hu⟩ := hit
    exact ⟨u.length,u,rfl,hu⟩
  obtain ⟨z,hz,ne⟩ := Nat.find_spec hp
  let suffix (j : Fin (z.length + 1)) (x : Q) : ℚ :=
    if M.evalFrom x (z.drop j.val) ∈ B then 1 else 0
  let test (i : Fin (z.length + 1)) (g : Q → ℚ) :=
    (∑ x ∈ X, a x * g (M.evalFrom x (z.take i.val))) - c
  let coord : Option Q → (Q → ℚ) → ℚ
    | none => fun _ => c
    | some x => fun g => g x
  have eq (i j : Fin (z.length+1)) :
      test i (suffix j) = (∑ x ∈ pre M X B (z.take i.val ++ z.drop j.val), a x) - c := by
    simp only [test,suffix,pre,sum_filter,DFA.evalFrom_of_append,mul_ite,mul_one,mul_zero]
  refine ⟨z,?_,ne⟩
  suffices z.length+1 ≤ Fintype.card (Option Q) by simpa using this
  apply CernyRectangles.triangular_bound suffix test coord
  · intro i
    simpa only [eq,List.take_append_drop,sub_ne_zero] using ne
  · intro i j hij
    rw [eq,sub_eq_zero]
    by_contra bad
    have less : (z.take i.val ++ z.drop j.val).length < Nat.find hp := by
      rw [List.length_append,List.length_take,List.length_drop]
      omega
    exact Nat.find_min hp less ⟨_,rfl,bad⟩
  · intro i
    have form : test i = (∑ x ∈ X, a x • coord (some (M.evalFrom x (z.take i.val)))) -
        coord none := by
      funext g
      simp only [test,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coord]
    rw [form]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (M.evalFrom x (z.take i.val)),rfl⟩))
      (Submodule.subset_span ⟨none,rfl⟩)

theorem no_level (hs : Sync M) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (proper : ∃ y, y ∉ B) (a : Q → ℚ) {c : ℚ} (nz : c ≠ 0)
    (all : ∀ u : List α, u.length ≤ Fintype.card Q → ∑ x ∈ pre M X B u, a x = c) :
    False := by
  obtain ⟨w,p,eq⟩ := hs
  obtain ⟨q,hq⟩ := proper
  obtain ⟨l,hl⟩ := sc p q
  have empty : pre M X B (w++l) = ∅ := by
    ext x
    simp [DFA.evalFrom_of_append,eq,hl,hq]
  obtain ⟨u,hu,bad⟩ := detect M X B a c ⟨w++l, by simpa [empty] using nz.symm⟩
  exact bad (all u hu)

/-- If every short word sends some point into B, then two preimages of different sizes intersect.
    If intersecting preimages always had the same size, each point could be assigned the reciprocal of that size. -/
theorem overlap (hs : Sync M) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (proper : ∃ y, y ∉ B)
    (all : ∀ u : List α, u.length ≤ Fintype.card Q → (pre M X B u).Nonempty) :
    ∃ u v : List α, u.length ≤ Fintype.card Q ∧ v.length ≤ Fintype.card Q ∧
      (pre M X B u).card < (pre M X B v).card ∧
      ∃ x, x ∈ pre M X B u ∧ x ∈ pre M X B v := by
  by_contra! none
  have same {u v : List α} (hu : u.length ≤ Fintype.card Q) (hv : v.length ≤ Fintype.card Q)
      {x : Q} (hx : x ∈ pre M X B u) (hy : x ∈ pre M X B v) :
      (pre M X B u).card = (pre M X B v).card :=
    le_antisymm (le_of_not_gt fun h => none v u hv hu h x hy hx)
      (le_of_not_gt fun h => none u v hu hv h x hx hy)
  have has (x : Q) : ∃ v : List α, v.length ≤ Fintype.card Q ∧ (x ∈ X → x ∈ pre M X B v) := by
    obtain ⟨p,hp⟩ := all [] (by simp)
    obtain ⟨v,hv,hit⟩ := move sc x (M.evalFrom p [])
    exact ⟨v,hv.le,fun hx => mem_pre.mpr ⟨hx,hit.symm ▸ (mem_pre.mp hp).2⟩⟩
  choose v len hit using has
  let a : Q → ℚ := fun x => ((pre M X B (v x)).card : ℚ)⁻¹
  apply no_level (X := X) hs sc proper a one_ne_zero
  intro u hu
  have pos : ((pre M X B u).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (all u hu)).ne'
  calc
    _ = ∑ _x ∈ pre M X B u, ((pre M X B u).card : ℚ)⁻¹ := by
      apply sum_congr rfl
      intro x hx
      unfold a
      rw [same (len x) hu (hit x (mem_pre.mp hx).1) hx]
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ pos]

/-- Every intermediate image requires overlapping preimages of size at least 2 and at least 3. -/
theorem Free.triple (f : Free M X B h) (hs : Sync M) (sc : ∀ x y, ∃ u, M.evalFrom x u = y)
    (nx : X.Nonempty) (nb : B.Nonempty) (proper : ∃ y, y ∉ B) (room : Fintype.card Q ≤ h) :
    ∃ u v : List α, u.length ≤ Fintype.card Q ∧ v.length ≤ Fintype.card Q ∧
      2 ≤ (pre M X B u).card ∧ (pre M X B u).card < (pre M X B v).card ∧
      3 ≤ (pre M X B v).card ∧ (∃ x, x ∈ pre M X B u ∧ x ∈ pre M X B v) ∧
      ¬ pre M X B u ⊆ pre M X B v := by
  obtain ⟨u,v,hu,hv,lt,x,hx,hy⟩ := overlap hs sc proper
    (fun _ len => f.nonempty sc nx nb (by omega) (len.trans room))
  have no : ¬ pre M X B u ⊆ pre M X B v :=
    fun sub => lt.ne (congrArg card (f u v (hu.trans room) (hv.trans room) sub))
  have two : 2 ≤ (pre M X B u).card := by
    by_contra! one
    exact no fun y h => (card_le_one_iff.mp (by omega : (pre M X B u).card ≤ 1) hx h) ▸ hy
  exact ⟨u,v,hu,hv,two,lt,by omega,⟨x,hx,hy⟩,no⟩

end CernyTrace
