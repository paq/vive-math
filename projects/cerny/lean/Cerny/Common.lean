module

public import Cerny.PriceIteration

/-!
# Subsets Simultaneously Injective Under Many Connecting Words

Form the graph with edges inside each preimage of the trailing word, pull it back along
connecting words, and overlay the results. Any drop in its independence number yields a
corresponding improvement in the price-level upper bound.
-/

@[expose] public section

namespace CernyCommon

open Finset CernyScale CernyRanks CernyReturn CernyFixedDepth CernyPriceIteration
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
local notation "n" => Fintype.card Q

/-- For every connecting word z, no two distinct states in R merge under zv. -/
def Independent (v : List α) (Z : Finset (List α)) (R : Finset Q) :=
  ∀ z ∈ Z, Set.InjOn (fun x => M.evalFrom x (z++v)) (R : Set Q)

omit [Fintype Q] in
/-- Keep one representative from each preimage of a single map. -/
theorem reps [Nonempty Q] (X : Finset Q) (f : Q → Q) :
    ∃ R ⊆ X, Set.InjOn f (R : Set Q) ∧ R.card = (X.image f).card := by
  have ex (y : Q) (hy : y ∈ X.image f) : ∃ x ∈ X, f x = y := mem_image.mp hy
  choose! g hg eq using ex
  have inj : Set.InjOn g (X.image f) := by
    intro a ha b hb h
    rw [← eq a ha,← eq b hb,h]
  refine ⟨(X.image f).image g,?_,?_,card_image_iff.mpr inj⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hg y hy
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [eq x hx,eq y hy] at h
    exact congrArg g h

variable {M} {v : List α} {q : ℕ}

/-- Bound the rank drop under composition by the price difference and the length of the middle word. -/
theorem loss (h : Opt M (2*q) v) (z : List α) :
    n^2*((states M v).card - (states M (v++z++v)).card) ≤
      (value M (2*q) - value M q) + q*z.length := by
  have upper := step h h z
  have eq := distance_eq M v z v
  have mono := value_mono M (Nat.le_mul_of_pos_left q (by decide : 0 < 2))
  have le : (states M (v++z++v)).card ≤ (states M v).card := by omega
  rw [Nat.mul_sub]
  have p := Nat.mul_le_mul_left (n^2) le
  have h1 := Nat.sub_add_cancel p
  have h2 := Nat.sub_add_cancel mono
  linarith only [h1,h2,upper,congrArg (n^2 * ·) eq]

/-- The upper bound on lost states multiplies the excess cost by the number of connecting words. -/
theorem common (h : Opt M (2*q) v) (Z : Finset (List α)) :
    ∃ R ⊆ states M v, Independent M v Z R ∧
      n^2*((states M v).card - R.card) ≤
        Z.card*(value M (2*q) - value M q) + q*(∑ z ∈ Z, z.length) := by
  let _ : Nonempty Q := ⟨M.start⟩
  induction Z using Finset.induction_on with
  | empty => exact ⟨_,Subset.rfl,by simp [Independent],by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨A,sub,safe,cap⟩ := ih
    obtain ⟨B,sub',inj,rank⟩ := reps (states M v) (fun x => M.evalFrom x (z++v))
    rw [states_append,← List.append_assoc] at rank
    have b := loss h z
    rw [← rank] at b
    refine ⟨A ∩ B,(inter_subset_left).trans sub,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|mem
      · exact inj.mono (by exact_mod_cast inter_subset_right)
      · exact (safe _ mem).mono (by exact_mod_cast inter_subset_left)
    · have c := card_union_add_card_inter A B
      have d := card_le_card (union_subset sub sub')
      have e : (states M v).card - (A ∩ B).card ≤
          ((states M v).card - A.card) + ((states M v).card - B.card) := by omega
      have bound := Nat.mul_le_mul_left (n^2) e
      rw [mul_add] at bound
      rw [card_insert_of_notMem hz,sum_insert hz,Nat.succ_mul,mul_add q]
      exact bound.trans ((Nat.add_le_add cap b).trans (by omega))

/-- It suffices to use at most K(i+1) connecting words so that every large subset is compressed
    by at least one of them. The size threshold preventing simultaneous injectivity is specified as n/D. -/
def Exposes (M : DFA α Q) (v : List α) (q K D i A : ℕ) :=
  ∃ Z : Finset (List α), Z.card ≤ K*(i+1) ∧ q*(∑ z ∈ Z, z.length) ≤ A*n^2 ∧
    ∀ R ⊆ states M v, Independent M v Z R →
      n ≤ D*((states M v).card - R.card)

variable {K D i A : ℕ}

theorem Exposes.signal (hit : Exposes M v q K D i A) (hk : 0 < K) (hd : 0 < D)
    (h : Opt M (2*q) v) : Signal M q ((1/((D:ℝ)*K))/((i:ℝ)+1)) A := by
  obtain ⟨Z,width,cheap,shrink⟩ := hit
  obtain ⟨R,sub,safe,charge⟩ := common h Z
  have pay := charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ width) cheap)
  have cnt := Nat.mul_le_mul_left (n^2) (shrink R sub safe)
  let L := D*(K*(i+1))
  have nat : n^3 ≤ L*(value M (2*q)-value M q) + L*(A*n^2) := by
    have d : D ≤ L := Nat.le_mul_of_pos_right _ (by positivity)
    have H := Nat.mul_le_mul_right (A*n^2) d
    unfold L at *
    linarith only [cnt,Nat.mul_le_mul_left D pay,H]
  have low := value_mono M (Nat.le_mul_of_pos_left q (by decide : 0 < 2))
  have real : (n:ℝ)^3 ≤ D*(K*((i:ℝ)+1))*((value M (2*q):ℝ) - value M q)
      + D*(K*((i:ℝ)+1))*(A*(n:ℝ)^2) := by
    unfold L at nat
    exact_mod_cast nat
  rw [signal_iff]
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)*(K*((i:ℝ)+1)) by positivity)
  have eq : (D:ℝ)*(K*((i:ℝ)+1)) * ((1/((D:ℝ)*K))/((i:ℝ)+1)) = 1 := by
    field_simp
  linarith only [real,congrArg (· * (n:ℝ)^3) eq]

/-- Whether this criterion holds is open; it suffices to establish it for strongly connected automata. -/
def Criterion (F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop) :=
  ∀ j : ℕ, 0 < j → ∃ K D : ℕ, 0 < K ∧ 0 < D ∧
    ∀ i : ℕ, ∃ A N : ℕ,
      ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
        F α Q M → Sync M → N ≤ Fintype.card Q →
          ∀ v, Opt M (2*(j*2^i)) v → Fintype.card Q < j*rest M v →
            Exposes M v (j*2^i) K D i A

theorem subcubic {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}
    (h : Criterion F) : Subcubic F := by
  apply harmonic
  intro j hj
  obtain ⟨K,D,hK,hD,test⟩ := h j hj
  refine ⟨1/((D:ℝ)*K),by positivity,?_⟩
  intro i
  obtain ⟨A,N,bound⟩ := test i
  refine ⟨A,N,?_⟩
  intro α Q _ _ M mem hs large v opt high
  exact (bound M mem hs large v opt high).signal hK hD opt

open CernyFixedReduction in
theorem general (h : Criterion Strong.{u,v}) : Subcubic All.{u,v} :=
  reduction (subcubic h)

end CernyCommon
