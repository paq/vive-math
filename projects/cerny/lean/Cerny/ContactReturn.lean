module

public import Cerny.ContactPacking

/-!
# Extremum-Preserving Return Words

One can move from any state to any other while staying in the equivalence class of the empty word.
Repeating this operation within the prescribed time bound does not increase the set-difference cap.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernyLabels

def classes := CernyLinkPacking.bound sep

omit [Fintype V] in
theorem triangle (hr : 0 ≤ r) (A B C : Finset V) :
    mass r (A \ C) ≤ mass r (A \ B)+mass r (B \ C) := by
  have h : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)
  linarith only [mass_mono hr h,mass_union r (A \ B) (B \ C),
    mass_nonneg hr ((A \ B) ∩ (B \ C))]

omit [Fintype V] in
theorem piece_append (M : DFA α V) (A : Finset V) (u w : List α) :
    piece M A (u ++ w) = piece M (piece M A u) w := by
  simp [piece,DFA.evalFrom_of_append,image_image,Function.comp_def]

omit [Fintype V] in
theorem piece_diff (hr : 0 ≤ r) (M : DFA α V) (A B : Finset V) (w : List α) :
    mass r (piece M A w \ piece M B w) ≤ mass r (A \ B) := by
  refine (mass_mono hr ?_).trans (mass_image hr (fun x => M.evalFrom x w) (A \ B))
  intro q hq
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hz,fun mem => hb (mem_image_of_mem _ mem)⟩)

omit [Nonempty I] in
theorem Sample.reverse (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : w.length ≤ K) (hv : v.length ≤ K)
    (near : mass r (piece M A w \ piece M A v) ≤ gap) :
    mass r (piece M A v \ piece M A w) ≤ gap := by
  apply h.close ex hv hw
  have rev := mass_diff r (piece M A v) (piece M A w)
  rw [inter_comm] at rev
  have le : mass r (piece M A v) ≤ mass r A := mass_image h.pos.le _ _
  have loss := h.keep w hw A
  unfold gap tiny at *
  linarith only [near,loss,rev,le,mass_diff r (piece M A w) (piece M A v)]

omit [Nonempty I] in
theorem Sample.reflect (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : w.length ≤ K) (hv : v.length ≤ K) (z : α) (hp : 1 ≤ K)
    (near : mass r (piece M A (w ++ [z]) \ piece M A (v ++ [z])) ≤ gap) :
    mass r (piece M A w \ piece M A v) ≤ gap := by
  apply h.close ex hw hv
  let X := piece M A w
  let Y := piece M A v
  have l := mass_image_inter (e := tiny) h.pos.le
    (fun x => M.evalFrom x [z]) (h.keep [z] hp) X Y
  have loss := h.keep [z] hp X
  rw [piece_append,piece_append] at near
  change mass r (piece M X [z] ∩ piece M Y [z]) ≤ mass r (X ∩ Y)+tiny at l
  change mass r (piece M X [z] \ piece M Y [z]) ≤ gap at near
  change mass r (X \ Y) ≤ _
  unfold gap tiny at *
  linarith only [l,loss,near,mass_diff r X Y,mass_diff r (piece M X [z]) (piece M Y [z])]

theorem Sample.return_word (h : Sample M r a F K) (ex : Extreme r a F A)
    (hk : 2*classes+1 ≤ K) (one : ∀ x y, ∃ z, M.step x z = y)
    (sync : CernyReturn.Sync M) (x y : V) :
    ∃ w : List α, w.length ≤ 2*classes ∧ M.evalFrom x w = y ∧
      mass r (piece M A w \ A) ≤ gap := by
  classical
  let W := {u : List α // u.length ≤ K}
  let T := fun w : W => piece M A w.val
  let R : Setoid W := {
    r := fun u v => mass r (T u \ T v) ≤ gap
    iseqv := {
      refl := fun _ => by simp [mass,gap]
      symm := fun {u v} => h.reverse ex u.property v.property
      trans := fun {u v w} uv vw => h.close ex u.property w.property (by
        change mass r (T u \ T w) ≤ 5*gap
        linarith only [uv,vw,triangle h.pos.le (T u) (T v) (T w),show 0 ≤ gap by norm_num [gap]])
    }
  }
  let S := fun q : Quotient R => T q.out
  have imp (x y : Quotient R) (close : mass r (S x \ S y) ≤ gap) : x = y := by
    have eq : Quotient.mk R x.out = Quotient.mk R y.out := Quotient.sound close
    rwa [Quotient.out_eq, Quotient.out_eq] at eq
  let _ : Fintype (Quotient R) := Fintype.ofInjective S (by
    intro x y he
    apply imp
    rw [he]
    simp [gap,mass])
  have bd : Fintype.card (Quotient R) ≤ classes := by
    apply packing (F := F) h.pos h.top S
    intro x y ne
    exact h.separate ex x.out.property y.out.property (lt_of_not_ge fun q => ne (imp x y q)).le
  let ℓ := fun u : List α => if hu : u.length ≤ K then Quotient.mk R ⟨u,hu⟩ else Quotient.mk R ⟨[],by simp⟩
  have iff (u v : List α) (hu : u.length ≤ K) (hv : v.length ≤ K) :
      ℓ u = ℓ v ↔ mass r (piece M A u \ piece M A v) ≤ gap := by
    unfold ℓ
    rw [dite_eq_left hu,dite_eq_left hv]
    exact Quotient.eq
  have ref : AppendReflectsEq ℓ (2*classes) := by
    intro u v hu hv z he
    exact (iff u v (by omega) (by omega)).mpr
      (h.reflect ex (by omega) (by omega) z (by omega)
        ((iff _ _ (by simp; omega) (by simp; omega)).mp he))
  have cover := initial_covers bd ref one sync (Set.singleton_nonempty x)
  have hy : y ∈ reached M {x} ℓ (2*classes) (ℓ []) := by rw [cover]; trivial
  obtain ⟨w,hw,he,z,hz,hzy⟩ := hy
  rw [Set.mem_singleton_iff.mp hz] at hzy
  exact ⟨w,hw,hzy,by simpa [piece] using (iff w [] (by omega) (by simp)).mp he⟩

omit [Nonempty I] in
theorem Sample.compose (h : Sample M r a F K) (ex : Extreme r a F A)
    (hw : (w ++ v).length ≤ K)
    (left : mass r (piece M A w \ A) ≤ gap) (right : mass r (piece M A v \ A) ≤ gap) :
    mass r (piece M A (w ++ v) \ A) ≤ gap := by
  have k := h.close ex hw (show (@List.nil α).length ≤ K by simp)
  have z : piece M A [] = A := by simp [piece]
  rw [z] at k
  apply k
  rw [piece_append]
  linarith only [triangle h.pos.le (piece M (piece M A w) v) (piece M A v) A,
    (piece_diff h.pos.le M (piece M A w) A v).trans left,right,show 0 ≤ gap by norm_num [gap]]

end CernyContact
