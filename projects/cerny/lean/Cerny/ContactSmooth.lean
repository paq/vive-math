module

public import Cerny.ContactMoments

/-!
# Using a Common Average Across All Subsets

Each term of the initial sequence is an image of a set B. Appending the sequence shifted by
a common word nearly preserves lower bounds on intersection averages with every subset.
The sequence is extended only when a truncated intersection average fails to be preserved.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernyPositivePart
variable {n : ℕ} {d : ℚ}

def Spread (r a d : ℚ) (F : I → Finset V) : Prop :=
  ∀ U, a * mass r U ≤ mass r (univ : Finset V) * avg (fun i => mass r (U ∩ F i)) + d

theorem Spread.image (flat : Spread r a d F) (hr : 0 < r) (top : μ ≤ 1)
    (ha : 0 ≤ a) (up : a ≤ 1) {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) :
    Spread r a (d+2*e) (fun i => (F i).image f) := by
  intro U
  let V₀ := univ.filter fun x => f x ∈ U
  have gap : mass r U ≤ mass r V₀ + e := by
    have sub : U ∩ univ.image f ⊆ V₀.image f := by
      intro y hy
      obtain ⟨h,h'⟩ := mem_inter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)
    linarith only [mass_union r U (univ.image f),mass_mono hr.le (subset_univ (U ∪ univ.image f)),
      pr.loss univ,mass_mono hr.le sub,mass_image hr.le f V₀]
  have sub (i : I) : (V₀ ∩ F i).image f ⊆ U ∩ (F i).image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp u).2,mem_image_of_mem _ v⟩
  have cmp (i : I) : mass r (V₀ ∩ F i) ≤ mass r (U ∩ (F i).image f) + e :=
    (pr.loss _).trans (add_le_add (mass_mono hr.le (sub i)) le_rfl)
  linarith only [flat V₀,mul_le_mul_of_nonneg_left (avg_le_add cmp) (mass_nonneg hr.le (univ : Finset V)),
    mul_le_mul_of_nonneg_right top he,mul_le_mul_of_nonneg_left gap ha,mul_le_mul_of_nonneg_right up he]

theorem Spread.join [Nonempty (Fin n)] {A : Fin n → Finset V} (flat : Spread r a d A)
    (hr : 0 < r) (top : μ ≤ 1) (ha : 0 ≤ a) (up : a ≤ 1)
    {f : V → V} (pr : Nearly G r e f) (he : 0 ≤ e) :
    Spread r a (d+e) (Fin.append A (fun i => (A i).image f)) := by
  intro U
  rw [avg_join A (fun i => (A i).image f) (fun Y => mass r (U ∩ Y))]
  linarith only [flat U,flat.image hr top ha up pr he U]

omit [Fintype V] in
theorem push [Nonempty (Fin n)] (hr : 0 < r) {f : V → V}
    (pr : Nearly G r e f) (he : 0 ≤ e) (A : Fin n → Finset V) (U : Finset V) :
    deficit r A U ≤ deficit r (fun i => (A i).image f) (U.image f) + e := by
  apply avg_le_add
  intro i
  unfold miss
  refine max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) he
  linarith only [mass_image_inter hr.le f pr.loss U (A i),
    le_max_right 0 (t-mass r (U.image f ∩ (A i).image f))]

def room (J : ℕ) := 2*J^2

def limit (J : ℕ) := J+J*room J

theorem limit_le (hj : 100 ≤ J) : limit J + room J ≤ CernyResolution.resolution J := by
  have k : 5*J^3 ≤ J^8 := by
    have ld : 5 ≤ J^5 := by
      have q := Nat.le_self_pow (by decide : 5 ≠ 0) J
      omega
    rw [show 8 = 5+3 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ ld
  have p : 0 < J := by omega
  have bound : limit J + room J ≤ 5*J^3 := by
    have a := Nat.pow_le_pow_right p (by decide : 1 ≤ 3)
    have b := Nat.pow_le_pow_right p (by decide : 2 ≤ 3)
    unfold limit room
    linarith only [a,b]
  exact (bound.trans k).trans (CernyResolution.coarse _)

theorem precision (s : Scale J) : 2*(1/(J:ℚ)) ≤ 1/10^70 := by
  obtain ⟨m,k,b,η,ctrl,pos,_,err,_⟩ := s
  linarith only [err,mul_nonneg (ctrl 0).1 pos.le,
    show 0 ≤ (2:ℚ)/((m:ℚ)+1) by positivity]

omit [DecidableEq V] in
theorem control_error (s : Scale J) (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (jp : 0 < J) : (J:ℚ)*e ≤ 1/10^70 := by
  have small := precision s
  have costs : 100*e ≤ (1/(J:ℚ))^6 := by
    have k := h.cost
    rw [← pow_mul] at k
    exact k
  have u : 100*e ≤ (1/(J:ℚ))^2 :=
    costs.trans (pow_le_pow_of_le_one (by positivity) (by linarith only [small]) (by decide))
  have id : (J:ℚ) * (1/(J:ℚ))^2 = 1/(J:ℚ) := by field_simp
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℚ) J),id,small]

omit [Fintype V] in
theorem append_all (M : DFA α V) (B : Finset V) (W : Fin n → List α) (w : List α) :
    family M B (Fin.append W (fun i => W i ++ w)) =
      Fin.append (family M B W) (fun i => (family M B W i).image (fun q => M.evalFrom q w)) := by
  funext i
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i
  · intro j
    simp only [family,Fin.append_left]
  · intro j
    simp only [family,Fin.append_right,image_image,Function.comp_def,DFA.evalFrom_of_append]

theorem balanced (s : Scale J) (d : Data G r p e ((1/(J:ℚ))^2) 0)
    (hj : 100 ≤ J) (pr : Preserves M G r e (CernyResolution.resolution J))
    (he : e ≤ 2*(1/(J:ℚ))) (big : 1/2 ≤ μ)
    (ha : 1/10 ≤ a) (up : a ≤ 1)
    (large : a ≤ mass r B + 1/10^70)
    {n₀ : ℕ} (hn : 0 < n₀) (start : Fin n₀ → List α) (short : ∀ i, (start i).length ≤ J)
    (flat : Spread r a (1/10^70) (family M B start)) :
    ∃ n : ℕ, 0 < n ∧ ∃ W : Fin n → List α, (∀ i, (W i).length ≤ limit J) ∧
      Sample M r a (family M B W) (room J) := by
  have jp : 0 < J := by omega
  have jcost := control_error s d jp
  have inv := precision s
  have lim := limit_le hj
  have ep := he.trans inv
  obtain ⟨m,k,b,η,ctrl,pos,_,err,small,count⟩ := s
  let L := range (k+1)
  have sum : 0 ≤ ∑ j ∈ L, (j:ℚ) := by positivity
  have budget : 100*(∑ j ∈ L, (j:ℚ))*e ≤ η^2 := by
    change 200*(∑ i ∈ L, (i:ℚ))*(1/(J:ℚ)) ≤ η^2 at small
    linarith only [small,mul_le_mul_of_nonneg_left he sum]
  by_contra! fail
  have build (u : ℕ) (hu : u ≤ J) :
      ∃ n : ℕ, 0 < n ∧ ∃ W : Fin n → List α, (∀ i, (W i).length ≤ J+u*room J) ∧
        Spread r a (1/10^70+u*e) (family M B W) ∧
        (∑ j ∈ L, energy r j (family M B W))+u*η^2/32 ≤ (L.card:ℚ) := by
    induction u with
    | zero =>
      have : Nonempty (Fin n₀) := ⟨⟨0,hn⟩⟩
      refine ⟨n₀,hn,start,by simpa using short,by simpa using flat,?_⟩
      simpa using sum_le_sum (s := L) fun j _ => energy_upper d.pos d.total j (family M B start)
    | succ u ih =>
      obtain ⟨n,hn,W,len,even,old⟩ := ih (by omega)
      have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      let T := family M B W
      have len' (i) : (W i).length ≤ limit J :=
        (len i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : u ≤ J)) _)
      have wrong : ¬ Sample M r a T (room J) := fail n hn W len'
      have move : ¬∀ w : List α, w.length ≤ room J → ∀ U, deficit r T U ≤ deficit r T (piece M U w)+tiny := by
        intro ok
        apply wrong
        refine ⟨d.pos,?_,big,d.total,ha,?_,?_,?_,ok⟩
        · have cap := d.unit
          unfold gap
          linarith only [cap,pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 1/J)
            (show (1:ℚ)/J ≤ 1/10^70 by linarith only [inv]) 2]
        · intro i
          have loss := (pr (W i) (by have := len' i; omega)).loss B
          unfold T family tiny
          linarith only [loss,large,ep]
        · intro U
          have cost := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr
            (by omega : u ≤ J)) d.error).trans jcost
          unfold tiny T
          linarith only [even U,cost]
        · intro w hw U
          unfold piece tiny
          linarith only [(pr w (by omega)).loss U,ep]
      push Not at move
      obtain ⟨w,hw,U,bad⟩ := move
      have near := pr w (by omega)
      let f := fun x => M.evalFrom x w
      have sep : ¬∀ j ∈ L, |moment r j (fun i => (T i).image f) (U.image f) -
          moment r j T (U.image f)| ≤ η := by
        intro same
        have h := clipped d.pos d.total _ _ (ctrl n) pos err _ same
        have k := push d.pos near d.error T U
        change deficit r T (U.image f)+tiny < deficit r T U at bad
        unfold tiny at bad
        unfold f at *
        linarith only [h,k,bad,ep]
      push Not at sep
      obtain ⟨j,hj,sep⟩ := sep
      have drop := sum_drop d.pos d.total near d.error pos budget T hj _ sep
      refine ⟨n+n,by omega,Fin.append W (fun i => W i ++ w),?_,?_,?_⟩
      · intro i
        rw [Nat.succ_mul,← Nat.add_assoc]
        refine Fin.addCases (m := n) (n := n) ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact (len j).trans (by omega)
        · intro j
          rw [Fin.append_right,List.length_append]
          exact Nat.add_le_add (len j) hw
      · rw [append_all,Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact even.join d.pos d.total (by linarith only [ha]) up near d.error
      · rw [append_all,Nat.cast_succ]
        unfold T at drop
        linarith only [drop,old]
  obtain ⟨_,_,W,_,_,bound⟩ := build J le_rfl
  change 32*(L.card:ℚ) < J*η^2 at count
  linarith only [count,bound,sum_nonneg (s := L) fun j _ =>
    energy_nonneg d.pos j (family M B W)]

end CernyContact
