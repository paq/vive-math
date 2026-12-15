module

public import Cerny.Delay
public import Cerny.Domains
public import Cerny.Thin

/-!
# Example showing the interval-image sufficient condition is not necessary

If the path length exceeds twice the interval length, every partition requires an interval consisting solely of a.
On that interval the image of all states barely shrinks, whereas a single occurrence of b
eliminates nearly half of the states, making the difference between the two ranks linear.
-/

@[expose] public section

namespace CernyDelayDomains

open Finset CernyRanks CernyDomains CernyDelay CernyDelay.Letter
open scoped Classical

variable (s : ℕ) [NeZero s] {K A : ℕ}

theorem end_low (x : State s s) (w : List Letter) (hit : b ∈ w) :
    ((machine s s).evalFrom x w).val ≤ s+w.length := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hit
  rw [DFA.evalFrom_of_append,DFA.evalFrom_cons,List.length_append,List.length_cons]
  have move := advance s s ((machine s s).step ((machine s s).evalFrom x l) b) r
  have low := b_inside s s ((machine s s).evalFrom x l)
  rw [DFA.evalFrom_singleton] at low
  omega

theorem pure (h : 2*K < s) {L : List (List Letter)} {q : State s s}
    (sync : ∀ x, (machine s s).evalFrom x L.flatten = q)
    (small : ∀ u ∈ L, u.length ≤ K) : ∃ u ∈ L, b ∉ u := by
  by_contra! each
  have transfer (x y : State s s) (lx : x.val ≤ s+K) (ly : y.val ≤ s+K)
      (eq : (machine s s).evalFrom x L.flatten = (machine s s).evalFrom y L.flatten) :
      label s s x = label s s y := by
    clear sync
    induction L generalizing x y with
    | nil =>
      simp only [List.flatten_nil,DFA.evalFrom_nil] at eq
      rw [eq]
    | cons u L ih =>
      have len := small u (by simp)
      have hit := each u (by simp)
      rw [List.flatten_cons,DFA.evalFrom_of_append,DFA.evalFrom_of_append] at eq
      apply labels s s u x y (by omega) (by omega)
      exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz))
        (fun z hz => each z (List.mem_cons_of_mem _ hz)) _ _
        ((end_low s x u hit).trans (by omega)) ((end_low s y u hit).trans (by omega)) eq
  have eq := transfer ⟨0,by omega⟩ ⟨s,by omega⟩ (Nat.zero_le _)
    (Nat.le_add_right s K) ((sync _).trans (sync _).symm)
  simp only [label, Nat.min_zero, min_self] at eq
  omega

theorem rank (h : 2*K < s) (u : List Letter) (short : u.length ≤ K) (pure : b ∉ u) :
    2*s-K ≤ (states (machine s s) u).card := by
  have eq : u = List.replicate u.length a := by
    apply List.eq_replicate_of_mem
    intro x hx
    cases x
    · rfl
    · exact (pure hx).elim
  let lift (p : Fin (2*s-K)) : State s s := ⟨p.val, by omega⟩
  let f (p : Fin (2*s-K)) : ↥(states (machine s s) u) :=
    ⟨(machine s s).evalFrom (lift p) u,mem_image_of_mem _ (mem_univ _)⟩
  have val (p : Fin (2*s-K)) :
      (f p).val.val = if p.val < s then p.val else p.val+u.length := by
    change ((machine s s).evalFrom (lift p) u).val = _
    conv_lhs => rw [eq,walk]
    simp only [lift]
    split_ifs <;> omega
  have inj : Function.Injective f := by
    intro p q e
    have := val p
    rw [e,val] at this
    apply Fin.ext
    split_ifs at this <;> omega
  simpa using Fintype.card_le_of_injective f inj

theorem failure (h : 4*(K+1) ≤ s) : ¬ Narrow (machine s s) 4 K := by
  rintro ⟨A,W,ka,_,_,⟨L,q,sync,steps⟩,small⟩
  have ha : 0 < A := by
    by_contra! zero
    have nil : L.flatten = [] := by
      apply List.flatten_eq_nil_iff.mpr
      intro l hl
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((steps l hl).1.trans zero))
    simp only [nil,DFA.evalFrom_nil] at sync
    have : (⟨0,by omega⟩ : State s s) = ⟨s,by omega⟩ := (sync _).trans (sync _).symm
    simp at this
    omega
  obtain ⟨u,hu,hb⟩ := pure s (K := K) (by omega) sync (fun l hl => (steps l hl).1.trans ka)
  obtain ⟨len,v,hv,sub⟩ := steps u hu
  have big := (rank s (K := K) (by omega) u (len.trans ka) hb).trans (card_le_card sub)
  have bad := small [b] (by
    rw [List.length_singleton,mul_one,Fintype.card_fin]
    exact (show K ≤ s+s by omega).trans (Nat.le_self_pow (by decide) _))
  have one : (states (machine s s) v).card - (states (machine s s) [b]).card ≤
      excess (machine s s) W [b] := single_le_sum (f := fun u =>
        (states (machine s s) u).card - (states (machine s s) [b]).card) (fun _ _ => Nat.zero_le _) hv
  rw [b_image,base_size] at one
  rw [Fintype.card_fin] at bad
  have cheap := (Nat.mul_le_mul_right (excess (machine s s) W [b])
    (show 4 ≤ 4*A by omega)).trans bad
  omega

private theorem low_mem {x : State s s} (h : x.val ≤ s) : x ∈ base s s :=
  mem_image.mpr ⟨⟨x.val,Nat.lt_succ_of_le h⟩,mem_univ _,rfl⟩

private theorem unique {w : List Letter} {x y : State s s}
    (hx : x ∈ run (machine s s) (base s s) w) (hy : y ∈ run (machine s s) (base s s) w)
    (ox : x ∉ base s s) (oy : y ∉ base s s) : x = y := by
  obtain ⟨h,clean,_⟩ := account (base_clean s s) w
  have i := (clean.2 x hx).resolve_left (fun lt => ox (low_mem s lt.le))
  have j := (clean.2 y hy).resolve_left (fun lt => oy (low_mem s lt.le))
  exact Fin.ext (by omega)

/-- At most one state appears outside B; bounds the number of missing states in B from the rank. -/
theorem missing (w : List Letter) :
    (base s s \ states (machine s s) w).card * (s+1) ≤ w.length+s+2 := by
  let B := base s s
  let X := run (machine s s) B w
  let Y := B \ states (machine s s) w
  have one : (X \ B).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨ix,ox⟩ := mem_sdiff.mp hx
    obtain ⟨iy,oy⟩ := mem_sdiff.mp hy
    exact unique s ix iy ox oy
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hy).2 ((image_mono _ (subset_univ _)) hx)
  have sub : X ∪ Y ⊆ B ∪ (X \ B) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · by_cases e : x ∈ B
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,e⟩)
    exact mem_union_left _ (mem_sdiff.mp h).1
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis] at le
  obtain ⟨u,_,cost⟩ := account (base_clean s s) w
  change B.card*(s+1)+u ≤ X.card*(s+1)+w.length+1 at cost
  change Y.card*(s+1) ≤ _
  linarith only [cost,Nat.mul_le_mul_right (s+1) (le.trans (Nat.add_le_add_left one _)),Nat.zero_le u]

theorem thin (p : ℕ) (h : p ≤ s) :
    CernyThin.Thin (machine s s) (base s s) ∅ 2 p (8*p) := by
  constructor
  · rw [Fintype.card_fin,base_size]
    omega
  · intro u short
    rw [Fintype.card_fin] at short ⊢
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    linarith only [Nat.mul_le_mul_left p (missing s u),short,
      Nat.mul_le_mul_right (s+2) h,Nat.zero_le (s^2)]
  · simp
  · exact fun _ _ _ hx hy ne ox oy => (ne (unique s hx hy ox oy)).elim

end CernyDelayDomains
