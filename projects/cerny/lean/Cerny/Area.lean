module

public import Cerny.FixedDepth

/-!
# Total Cost from Mergeable Pairs and Unavoidable Sets

Let α(t) be the maximum size of a set in which no pair merges within time t.
Let ν(t) be the maximum number of pairwise disjoint sets that are unavoidable within time t.
They bound the rank that fails to decrease when extending a word at its suffix or prefix, respectively.
Summing the smaller of the two upper bounds over time yields the total cost.
-/

@[expose] public section

namespace CernyArea

open Finset CernyThreshold CernyRanks CernyReturn CernyFixedDepth
open scoped Classical

universe u v
variable {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

def Hit (t : ℕ) (S : Finset Q) : Prop :=
  ∀ z : List α, z.length ≤ t → ∃ x ∈ states M z, x ∈ S

def Pack (t : ℕ) (U : Finset (Finset Q)) : Prop :=
  (∀ S ∈ U, Hit M t S) ∧ (U : Set (Finset Q)).PairwiseDisjoint id

noncomputable def independence (t : ℕ) : ℕ :=
  (univ.filter fun S : Finset Q =>
    ∀ z : List α, z.length ≤ t → S.card ≤ (run M S z).card).sup Finset.card

noncomputable def packing (t : ℕ) : ℕ :=
  (univ.filter fun U : Finset (Finset Q) => Pack M t U).sup Finset.card

noncomputable def cap (t : ℕ) : ℕ := min (independence M t) (packing M t) - 1

def Wait (t : ℕ) (w : List α) : Prop :=
  ∀ l r : List α, l.length + r.length ≤ t → rest M w ≤ rest M (l ++ w ++ r)

def block (w : List α) (p : Q) := univ.filter fun x => M.evalFrom x w = p

variable {M} {t : ℕ} {w : List α}

theorem Wait.left (h : Wait M t w) (z : List α) (hz : z.length ≤ t) :
    states M (z ++ w) = states M w := by
  have a := h z [] (by simpa)
  simp only [List.append_nil, rest] at a
  have b := card_pos.mpr (states_nonempty M (z++w))
  apply eq_of_subset_of_card_le _ (by omega)
  rw [states, run_append]
  exact image_mono _ (subset_univ _)

theorem Wait.hit (h : Wait M t w) {p : Q} (hp : p ∈ states M w) :
    Hit M t (block M w p) := by
  intro z hz
  rw [← h.left z hz, states, run_append] at hp
  obtain ⟨x,hx,eq⟩ := mem_image.mp hp
  exact ⟨x,hx,mem_filter.mpr ⟨mem_univ _,eq⟩⟩

theorem Wait.pack (h : Wait M t w) {S : Finset Q} (sub : S ⊆ states M w) :
    Pack M t (S.image (block M w)) := by
  constructor
  · intro A hA
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hA
    exact h.hit (sub hp)
  · intro A hA B hB ne
    obtain ⟨p,_,rfl⟩ := mem_image.mp hA
    obtain ⟨q,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun _ ha hb =>
      ne (congrArg _ ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))

theorem Wait.count (h : Wait M t w) {S : Finset Q} (sub : S ⊆ states M w) :
    (S.image (block M w)).card = S.card := by
  apply card_image_of_injOn
  intro p hp q _ eq
  obtain ⟨x,_,hx⟩ := h.hit (sub hp) [] (Nat.zero_le _)
  have hy : x ∈ block M w q := eq ▸ hx
  exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

theorem Wait.bound (h : Wait M t w) : rest M w ≤ cap M t := by
  apply Nat.sub_le_sub_right
  refine le_min ?_ ?_
  · apply le_sup_of_le (b := states M w) _ le_rfl
    refine mem_filter.mpr ⟨mem_univ _, fun z hz => ?_⟩
    have a := h [] z (by simpa)
    simp only [List.nil_append, rest] at a
    have b := card_pos.mpr (states_nonempty M (w++z))
    change (states M w).card ≤ (run M (run M univ w) z).card
    rw [← run_append]
    change (states M w).card ≤ (states M (w++z)).card
    omega
  · exact le_sup_of_le (mem_filter.mpr ⟨mem_univ _,h.pack Subset.rfl⟩) (h.count Subset.rfl).ge

variable (M) in
noncomputable def area (B r : ℕ) : ℕ := ∑ i ∈ range B, min r (cap M i)

theorem area_mono {r s : ℕ} (B : ℕ) (le : r ≤ s) : area M B r ≤ area M B s :=
  sum_le_sum (fun _ _ => min_le_min_right _ le)

theorem step_cost {r T B : ℕ} (le : T ≤ B) (h : ∀ i < T, r+1 ≤ cap M i) :
    T + area M B r ≤ area M B (r+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have cut : T + area M T r = area M T (r+1) := by
    have eq : T = ∑ _i ∈ range T, (1 : ℕ) := by simp
    conv_lhs => lhs; rw [eq]
    unfold area
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      have := h i (mem_range.mp hi)
      omega
  unfold area at *
  rw [sum_range_add, sum_range_add, ← add_assoc, cut]
  exact Nat.add_le_add_left (sum_le_sum fun i _ => by omega) _

theorem cheapest (hs : Sync M) (pos : 0 < rest M w) :
    ∃ (T : ℕ) (l r : List α), T ≤ (Fintype.card Q).choose 2 ∧
      l.length + r.length ≤ T ∧ rest M (l ++ w ++ r) < rest M w ∧
      ∀ i < T, Wait M i w := by
  have big : 1 < (states M w).card := by unfold rest at pos; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  obtain ⟨z,hz,less⟩ := drop_of_merge M hx hy ne (pair_bound M hs x y)
  have better : rest M ([] ++ w ++ z) < rest M w := by
    rw [List.nil_append, rest, states, run_append]
    change (run M (states M w) z).card - 1 < (states M w).card - 1
    omega
  let C (T : ℕ) := ∃ l r : List α, l.length + r.length ≤ T ∧
    rest M (l ++ w ++ r) < rest M w
  have pay : C ((Fintype.card Q).choose 2) := ⟨[], z, by simpa, better⟩
  have ex : ∃ T, C T := ⟨_, pay⟩
  obtain ⟨l,r,len,lt⟩ := Nat.find_spec ex
  exact ⟨_,l,r,Nat.find_min' ex pay,len,lt,fun i hi l r h =>
    le_of_not_gt fun g => Nat.find_min ex hi ⟨l,r,h,g⟩⟩

theorem tail (hs : Sync M) (r : ℕ) (le : rest M w ≤ r) :
    ∃ z : List α, z.length ≤ w.length + area M ((Fintype.card Q).choose 2) r ∧
      ∃ q, ∀ x, M.evalFrom x z = q := by
  induction r generalizing w with
  | zero =>
    obtain ⟨z,hz,reset⟩ := after M hs w
    rw [Nat.eq_zero_of_le_zero le,zero_mul,add_zero] at hz
    exact ⟨z,hz.trans (Nat.le_add_right ..),reset⟩
  | succ r ih =>
    by_cases h : rest M w ≤ r
    · obtain ⟨z,hz,reset⟩ := ih h
      exact ⟨z,hz.trans (Nat.add_le_add_left (area_mono _ (by omega)) _),reset⟩
    obtain ⟨T,l,u,ht,len,lt,stop⟩ := cheapest hs (w := w) (by omega)
    obtain ⟨z,hz,reset⟩ := ih (w := l++w++u) (by omega)
    have pay := step_cost (r := r) (M := M) ht fun i hi => le_trans (by omega) (stop i hi).bound
    rw [List.length_append,List.length_append] at hz
    exact ⟨z,by omega,reset⟩

/-- Charge once for each time at which neither suffix nor prefix extension is possible. -/
theorem reset (hs : Sync M) :
    ∃ z : List α, z.length ≤ ∑ t ∈ range ((Fintype.card Q).choose 2), cap M t ∧
      ∃ q, ∀ x, M.evalFrom x z = q := by
  obtain ⟨z,hz,reset⟩ := tail hs _ (w := []) le_rfl
  rw [List.length_nil,zero_add] at hz
  exact ⟨z,hz.trans (sum_le_sum fun _ _ => min_le_right ..),reset⟩

/-- Counts how many pairwise disjoint sets of size at most k can be chosen. -/
noncomputable def small (M : DFA α Q) (t k : ℕ) : ℕ :=
  (univ.filter fun U : Finset (Finset Q) => Pack M t U ∧
    ∀ S ∈ U, S.card ≤ k).sup Finset.card

/-- Each small preimage uses at least one state, while each large preimage uses at least k+1 states. -/
theorem Wait.cells (h : Wait M t w) (k : ℕ) :
    (k+1)*(states M w).card ≤ Fintype.card Q + k*small M t k := by
  let R := (states M w).filter fun p => (block M w p).card ≤ k
  have sub := show R ⊆ states M w from filter_subset _ _
  have count : R.card ≤ small M t k := by
    refine le_sup_of_le (mem_filter.mpr ⟨mem_univ _,h.pack sub,?_⟩) (h.count sub).ge
    intro S hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2
  have sum : Fintype.card Q = ∑ p ∈ states M w, (block M w p).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun x => M.evalFrom x w)
      (fun x _ => mem_image_of_mem _ (mem_univ x))
  calc
    _ = ∑ _p ∈ states M w, (k+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ states M w, ((block M w p).card +
          if (block M w p).card ≤ k then k else 0) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨x,_,hx⟩ := h.hit hp [] (Nat.zero_le _)
      have := card_pos.mpr (show (block M w p).Nonempty from ⟨x,hx⟩)
      split <;> omega
    _ = Fintype.card Q + k*R.card := by
      rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← sum,mul_comm _ k]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left k count) _

theorem Wait.large (h : Wait M t w) {k : ℕ} (big : Fintype.card Q < k*rest M w) :
    Fintype.card Q < k^2*small M t k := by
  have rank := big.trans_le (Nat.mul_le_mul_left k (Nat.sub_le (states M w).card 1))
  linarith only [Nat.mul_le_mul_left k (h.cells k),rank,Nat.mul_le_mul_left k rank.le]

/-- It suffices to bound either non-merging sets or families of small unavoidable sets. -/
def Test (M : DFA α Q) (k t : ℕ) : Prop :=
  k * (independence M t - 1) ≤ Fintype.card Q ∨ k^2 * small M t k ≤ Fintype.card Q

theorem Test.progress {k q b : ℕ} (h : Test M k t) (cheap : q*t ≤ b)
    (big : Fintype.card Q < k*rest M w) : Progress M q b w := by
  by_contra stop
  have g : Wait M t w :=
    fun l r len => frozen stop l r ((Nat.mul_le_mul_left q len).trans cheap)
  rcases h with h | h
  · apply big.not_ge
    apply le_trans _ h
    exact Nat.mul_le_mul_left _ (g.bound.trans (Nat.sub_le_sub_right (min_le_left ..) _))
  · exact (g.large big).not_ge h

theorem fixed (hs : Sync M) {k A : ℕ} (hk : 0 < k)
    (h : Test M k t) (cheap : 2*k*t ≤ Fintype.card Q^2 + 2*k*A*Fintype.card Q) :
    ∃ w : List α, k*w.length ≤ (Fintype.card Q)^3 + k*A*(Fintype.card Q)^2 ∧
      ∃ z, ∀ x, M.evalFrom x w = z :=
  fixed_bound hs k A hk fun _ _ big => h.progress cheap big

variable {F : ∀ (α : Type u) (Q : Type v) [Fintype Q], DFA α Q → Prop}

omit [Fintype Q] [DecidableEq Q] in
theorem quadratic (h : ∀ k : ℕ, 0 < k → ∃ A N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q → Test M k (A*Fintype.card Q)) :
    QuadraticFraction F := by
  apply linear_iff.mp
  intro k hk
  obtain ⟨A,N,g⟩ := h k hk
  exact ⟨A,N,fun M hf hs hn _ _ big => (g M hf hs hn).progress (by simp) big⟩

omit [Fintype Q] [DecidableEq Q] in
theorem subcubic (h : ∀ k : ℕ, 0 < k → ∃ A N : ℕ,
    ∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
      F α Q M → Sync M → N ≤ Fintype.card Q →
        Test M k ((Fintype.card Q^2 + 2*k*A*Fintype.card Q) / (2*k))) :
    Subcubic F := by
  apply small_iff.mp
  intro k hk
  obtain ⟨A,N,g⟩ := h k hk
  exact ⟨A,N,fun M hf hs hn _ _ big =>
    (g M hf hs hn).progress (Nat.mul_div_le ..) big⟩

end CernyArea
