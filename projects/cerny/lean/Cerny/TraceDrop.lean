module

public import Cerny.TraceFamily

/-!
# Turning preimage overlap into a rank drop

Three states landing in B need not have the same destination. Fix the final
word z in advance and restrict candidate destinations to Qz ∩ B; this preserves
the antichain of preimages. If only one candidate remains, the original states
passing through it stay separated as a single group thereafter.
-/

@[expose] public section

namespace CernyTraceDrop

open Finset CernyRanks CernyReturn CernyThreshold CernyTrace CernyFixedReduction
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {B X : Finset Q} {T h : ℕ} {v w u z : List α}

theorem pre_append (M : DFA α Q) (X B : Finset Q) (u z : List α) :
    pre M X (pre M univ B z) u = pre M X B (u++z) := by
  ext x
  simp [DFA.evalFrom_of_append]

theorem pull (anti : Free M univ B T) (len : v.length+h+z.length ≤ T) :
    Free M (states M v) (pre M univ B z) h := by
  intro l r hl hr inc
  rw [pre_append,pre_append] at inc ⊢
  have cut (x : Q) (u : List α) :
      x ∈ pre M univ B (v++u) ↔ M.evalFrom x v ∈ pre M (states M v) B u := by
    rw [mem_pre,mem_pre,DFA.evalFrom_of_append]
    exact ⟨fun e => ⟨mem_image_of_mem _ (mem_univ x),e.2⟩,fun e => ⟨mem_univ x,e.2⟩⟩
  have eq := anti (v++(l++z)) (v++(r++z)) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
    (fun x hx => (cut x _).mpr (inc ((cut x _).mp hx)))
  apply Subset.antisymm inc
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_pre.mp hy).1
  exact (cut x _).mp (by rw [eq]; exact (cut x _).mpr hy)

theorem proper_pre (anti : Free M univ B T) (proper : ∃ y, y ∉ B)
    (len : z.length ≤ T) : ∃ y, y ∉ pre M univ B z := by
  by_contra! all
  have eq := anti [] z (by simp) len (fun x _ => all x)
  obtain ⟨y,hy⟩ := proper
  have mem := all y
  rw [← eq] at mem
  exact hy (by simpa using mem)

theorem gather (anti : Free M univ B T) (hs : Sync M) (sc : Strong α Q M)
    (nb : B.Nonempty) (proper : ∃ y, y ∉ B)
    (len : v.length+Fintype.card Q+z.length ≤ T) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      3 ≤ (pre M (states M v) B (u++z)).card := by
  have pos := anti.nonempty (u := z) sc ⟨M.start,mem_univ _⟩ nb (by omega) (by omega)
  obtain ⟨_,l,_,hl,_,_,big,_⟩ := (pull anti len).triple hs sc
    (states_nonempty M v) pos (proper_pre anti proper (by omega)) le_rfl
  exact ⟨l,hl,by rwa [← pre_append]⟩

theorem account (M : DFA α Q) (X B : Finset Q) (u z : List α) :
    (run M X (u++z)).card + (pre M X B (u++z)).card ≤ X.card + (states M z ∩ B).card := by
  let A := pre M X B (u++z)
  have sub : run M X (u++z) ⊆ run M (X \ A) (u++z) ∪ (states M z ∩ B) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hit : M.evalFrom x (u++z) ∈ B
    · refine mem_union_right _ (mem_inter.mpr ⟨?_,hit⟩)
      rw [DFA.evalFrom_of_append]
      exact mem_image_of_mem _ (mem_univ _)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨hx,fun h => hit (mem_pre.mp h).2⟩))
  have low := (card_le_card sub).trans (card_union_le _ _)
  have rem := run_le M (X \ A) (u++z)
  have add : (X \ A).card + A.card = X.card :=
    card_sdiff_add_card_eq_card (fun x hx => (mem_pre.mp hx).1)
  change _ + A.card ≤ _
  omega

theorem step (anti : Free M univ B T) (hs : Sync M) (sc : Strong α Q M)
    (nb : B.Nonempty) (proper : ∃ y, y ∉ B)
    (len : v.length+Fintype.card Q+z.length ≤ T) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      (states M (v++(u++z))).card + 3 ≤ (states M v).card + (states M z ∩ B).card := by
  obtain ⟨u,hu,h⟩ := gather anti hs sc nb proper len
  refine ⟨u,hu,?_⟩
  rw [states,run_append]
  exact (Nat.add_le_add_left h _).trans (account M (states M v) B u z)

theorem repeat_drop (anti : Free M univ B T) (hs : Sync M) (sc : Strong α Q M)
    (nb : B.Nonempty) (proper : ∃ y, y ∉ B) (r : ℕ)
    (len : v.length+r*(Fintype.card Q+z.length) ≤ T) :
    ∃ l : List α, l.length ≤ r*(Fintype.card Q+z.length) ∧
      (states M (v++l)).card + 3*r ≤ (states M v).card + r*(states M z ∩ B).card := by
  induction r with
  | zero => exact ⟨[], by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨l,hl,drop⟩ := ih (by omega)
    obtain ⟨u,hu,d⟩ := step anti hs sc nb proper (v := v++l) (z := z)
      (by rw [List.length_append]; omega)
    refine ⟨l++(u++z),by simp only [List.length_append,Nat.succ_mul]; omega,?_⟩
    rw [← List.append_assoc,Nat.mul_succ 3 r,Nat.succ_mul r]
    omega

/-- Record in D the states that cannot merge with any other state within remaining time T. -/
def Shield (M : DFA α Q) (X D : Finset Q) (T : ℕ) : Prop :=
  D ⊆ X ∧ ∀ p ∈ D, ∀ y ∈ X, Merges M T p y → y = p

variable {D : Finset Q}

omit [Fintype Q] in
theorem Shield.push (h : Shield M X D T) (len : u.length ≤ T) :
    Shield M (run M X u) (run M D u) (T-u.length) ∧ (run M D u).card = D.card := by
  have part : Shield M (run M X u) (run M D u) (T-u.length) := by
    refine ⟨image_mono _ h.1,?_⟩
    intro p hp y hy hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,e⟩ := hit
    have eq := h.2 x hx z hz ⟨u++l,by rw [List.length_append]; omega,
      by simpa only [DFA.evalFrom_of_append] using e⟩
    rw [eq]
  refine ⟨part,card_image_iff.mpr ?_⟩
  intro x hx y hy eq
  exact (h.2 x hx y (h.1 hy) ⟨u,len,eq⟩).symm

omit [Fintype Q] in
theorem Shield.fresh (h : Shield M X D T) (len : u.length ≤ T)
    (one : (run M X u ∩ B).card ≤ 1) (big : 2 ≤ (pre M X B u).card)
    {p : Q} (hp : p ∈ B) : p ∉ run M D u := by
  intro mem
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp big
  have eq (q) (hq : q ∈ pre M X B u) : q = x := by
    obtain ⟨hq,hit⟩ := mem_pre.mp hq
    refine h.2 _ hx q hq ⟨u,len,card_le_one_iff.mp one ?_ ?_⟩
    · exact mem_inter.mpr ⟨mem_image_of_mem _ (h.1 hx),hp⟩
    · exact mem_inter.mpr ⟨mem_image_of_mem _ hq,hit⟩
  exact ne ((eq y hy).trans (eq z hz).symm)

theorem singleton (anti : Free M univ B (T+Fintype.card Q)) (sc : Strong α Q M)
    (nb : B.Nonempty) (len : v.length ≤ T) {p : Q} (one : states M v ∩ B = {p}) :
    Shield M (states M v) {p} (T-v.length) := by
  have point : p ∈ states M v := (mem_inter.mp (by rw [one]; simp : p ∈ states M v ∩ B)).1
  have f := pull (z := []) (h := T-v.length+Fintype.card Q) anti
    (show v.length+(T-v.length+Fintype.card Q)+[].length ≤ T+Fintype.card Q by simp; omega)
  have eq : pre M univ B [] = B := by ext x; simp
  rw [eq] at f
  have mem : pre M (states M v) B [] = {p} := by
    rw [← one]
    ext x
    simp
  refine ⟨singleton_subset_iff.mpr point,?_⟩
  intro q hq y hy hit
  obtain rfl := mem_singleton.mp hq
  exact f.isolated sc nb (Nat.zero_le _) (Nat.le_succ _) mem hy hit

theorem protect (anti : Free M univ B (T+Fintype.card Q)) (hs : Sync M) (sc : Strong α Q M)
    (nb : B.Nonempty) (proper : ∃ y, y ∉ B) (one : (states M z ∩ B).card ≤ 1)
    (r : ℕ) (len : v.length+r*(Fintype.card Q+z.length) ≤ T) :
    ∃ l : List α, l.length ≤ r*(Fintype.card Q+z.length) ∧
      (states M (v++l)).card + 2*r ≤ (states M v).card ∧
      ∃ D, D.card = r ∧ Shield M (states M (v++l)) D (T-(v++l).length) := by
  induction r with
  | zero =>
    refine ⟨[],by simp,by simp,∅,card_empty,?_⟩
    simp [Shield]
  | succ r ih =>
    rw [Nat.succ_mul r] at len
    obtain ⟨l,hl,drop,D,hD,bar⟩ := ih (by omega)
    obtain ⟨u,hu,h⟩ := gather anti hs sc nb proper (v := v++l) (z := z)
      (by rw [List.length_append]; omega)
    have short : (v++l).length+(u++z).length ≤ T := by
      simp only [List.length_append]; omega
    have g := account M (states M (v++l)) B u z
    have sub : run M (states M (v++l)) (u++z) ∩ B ⊆ states M z ∩ B := by
      rw [run_append]
      exact inter_subset_inter (image_mono _ (subset_univ _)) (Subset.refl _)
    have one' := (card_le_card sub).trans one
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h)
    obtain ⟨hx,hit⟩ := mem_pre.mp hx
    let p := M.evalFrom x (u++z)
    have single : run M (states M (v++l)) (u++z) ∩ B = {p} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ hx,hit⟩,
        fun _ hy => card_le_one_iff.mp one' hy (mem_inter.mpr ⟨mem_image_of_mem _ hx,hit⟩)⟩
    have spent : (u++z).length ≤ T-(v++l).length := by omega
    have fresh := bar.fresh spent one' (by omega) hit
    obtain ⟨keep,same⟩ := bar.push spent
    have state : states M ((v++l)++(u++z)) = run M (states M (v++l)) (u++z) :=
      run_append _ _ _ _
    rw [← state] at single keep g
    have add := singleton anti sc nb (by rw [List.length_append]; exact short) single
    have length_eq : ((v++l)++(u++z)).length = (v++l).length+(u++z).length := List.length_append
    rw [length_eq,← Nat.sub_sub] at add
    refine ⟨l++(u++z),by simp only [List.length_append,Nat.succ_mul r]; omega,?_⟩
    rw [← List.append_assoc,length_eq,← Nat.sub_sub,Nat.mul_succ 2 r]
    refine ⟨by omega,insert p (run M D (u++z)),by rw [card_insert_of_notMem fresh,same,hD],?_⟩
    exact ⟨insert_subset (singleton_subset_iff.mp add.1) keep.1,fun y hy =>
      (mem_insert.mp hy).elim (fun e => e.symm ▸ add.2 _ (mem_singleton_self p)) (keep.2 y)⟩

theorem budget (anti : Free M univ B (T+Fintype.card Q)) (hs : Sync M) (sc : Strong α Q M)
    (nb : B.Nonempty) (proper : ∃ y, y ∉ B) (one : (states M z ∩ B).card ≤ 1)
    (r : ℕ) (len : v.length+r*(Fintype.card Q+z.length) ≤ T) :
    3*r ≤ (states M v).card := by
  obtain ⟨l,_,low,D,eq,bar⟩ := protect anti hs sc nb proper one r len
  have := card_le_card bar.1
  omega

end CernyTraceDrop
