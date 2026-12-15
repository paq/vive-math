module

public import Cerny.Ranks

/-!
# Growing a merging clique

Remove the exceptional edges from the merge graph. When the remaining graph has no
large clique, we look for a short word that nearly avoids a specified neighborhood.
If no such word exists at some stage, we can add one more point merged simultaneously
by a single word. The word length and the neighborhood time can be chosen separately at each stage.
-/

@[expose] public section

namespace CernyCliqueGrowth

open Finset CernyExpansion CernyRanks CernyThreshold CernyTransport CernyReturn
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α}
variable {r δ γ ε : ℚ} {E : X → Finset X} {t ℓ s k m : ℕ} {S : Finset X}

/-- The intersection of a specified neighborhood with the word's image can be made small; the word is chosen per target point. -/
def Avoid (M : DFA α Q) (ι : X → Q) (r : ℚ) (ℓ s : ℕ) (ε : ℚ) : Prop :=
  ∀ z : X, ∃ f : X → X,
    (∃ w : List α, w.length ≤ ℓ ∧ ∀ x, M.evalFrom (ι x) w = ι (f x)) ∧
    mass r (graph M ι s z ∩ univ.image f) ≤ ε

/-- Every pair can be merged within time t, and no pair is exceptional. -/
def Good (M : DFA α Q) (ι : X → Q) (t : ℕ) (E : X → Finset X) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∈ graph M ι t x ∧ y ∉ E x

/-- m points can be merged to any specified point by a single word that maps the core into itself. -/
def Ready (M : DFA α Q) (ι : X → Q) (t : ℕ) (E : X → Finset X) (m ℓ : ℕ) : Prop :=
  ∀ z : X, ∃ A : Finset X, A.card = m ∧ Good M ι t E A ∧
    ∃ (f : X → X) (w : List α), w.length ≤ ℓ ∧
      (∀ x, M.evalFrom (ι x) w = ι (f x)) ∧ ∀ x ∈ A, f x = z

omit [Fintype Q] [DecidableEq X] in
theorem start : Ready M ι t E 1 ℓ := by
  intro z
  refine ⟨{z}, card_singleton _, ?_, id, [], Nat.zero_le _, fun _ => rfl, ?_⟩
  · simp [Good]
  · simp

omit [Fintype Q] [Fintype X] in
private theorem exceptional (hr : 0 ≤ r) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ) (A : Finset X) :
    mass r (A.biUnion E)*γ ≤ A.card*(3*δ) := by
  induction A using Finset.induction_on with
  | empty => simp [mass]
  | @insert x A hx ih =>
    rw [biUnion_insert, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    have sub : mass r (E x ∪ A.biUnion E) ≤ mass r (E x) + mass r (A.biUnion E) := by
      linarith only [mass_union r (E x) (A.biUnion E), mass_nonneg hr (E x ∩ A.biUnion E)]
    linarith only [mul_le_mul_of_nonneg_right sub hg.le, row x, ih]

/-- Merge to a point whose time-s neighborhood cannot be avoided, then pick a new point. -/
theorem grow (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hg : 0 < γ) (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (err : (m : ℚ)*(3*δ) ≤ ε*γ) (room : ℓ+s ≤ t)
    (ready : Ready M ι t E m ℓ) (fail : ¬Avoid M ι r ℓ s ε)
    {b : ℕ} (cost : ℓ+s+Fintype.card Q+v.length ≤ b) :
    Ready M ι t E (m+1) b := by
  obtain ⟨z, hz⟩ := not_forall.mp fail
  obtain ⟨A, card, good, f, w, hw, hf, image⟩ := ready z
  have bound : mass r (A.biUnion E) ≤ ε := by
    apply le_of_mul_le_mul_right _ hg
    have h := exceptional hr hg row A
    rw [card] at h
    exact h.trans err
  have off : ¬graph M ι s z ∩ univ.image f ⊆ (A.biUnion E).image f := by
    intro sub
    exact hz ⟨f, ⟨w, hw, hf⟩, (mass_mono hr sub).trans ((mass_image hr _ _).trans bound)⟩
  obtain ⟨p, hp, outside⟩ := not_subset.mp off
  obtain ⟨adj, im⟩ := mem_inter.mp hp
  obtain ⟨y, _, rfl⟩ := mem_image.mp im
  obtain ⟨ne, u, hu, merge⟩ := mem_graph.mp adj
  have fresh : y ∉ A := fun h => ne (image y h)
  have free (x : X) (hx : x ∈ A) : y ∉ E x :=
    fun h => outside (mem_image_of_mem _ (mem_biUnion.mpr ⟨x, hx, h⟩))
  let q := M.evalFrom (ι z) u
  have same (x : X) (hx : x ∈ insert y A) : M.evalFrom (ι x) (w ++ u) = q := by
    rw [DFA.evalFrom_of_append, hf]
    rcases mem_insert.mp hx with rfl | ha
    · exact merge.symm
    · rw [image x ha]
  have edge (i : X) (hi : i ∈ insert y A) (j : X) (hj : j ∈ insert y A) (h : i ≠ j) :
      j ∈ graph M ι t i :=
    mem_graph.mpr ⟨h.symm, w ++ u, by rw [List.length_append]; omega,
      (same i hi).trans (same j hj).symm⟩
  have bigger : Good M ι t E (insert y A) := by
    intro i hi j hj h
    have ij := edge i hi j hj h
    have ji := edge j hj i hi h.symm
    refine ⟨ij, ?_⟩
    rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hj with rfl | c
    · exact (h rfl).elim
    · exact fun bad => free _ c (symm _ _ ij ji bad)
    · exact free _ a
    · exact (good _ a _ c h).2
  intro z'
  obtain ⟨a, ha⟩ := core.onto z'
  obtain ⟨w₀, he⟩ := sc q a
  obtain ⟨d, hd, hit⟩ := short_detect M {q} id
    (fun x => if x = a then 1 else 0) ⟨w₀, by simp [he]⟩
  have reach : M.evalFrom q d = a := by simpa using hit
  refine ⟨insert y A, by rw [card_insert_of_notMem fresh, card], bigger,
    fun x => π (M.evalFrom (M.evalFrom (ι x) (w ++ u)) d), w ++ u ++ d ++ v,
    by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro x
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    exact (core.factor _).symm
  · intro x hx
    simp only [same x hx, reach, ha]

/-- Try k candidate stages in order; if all fail, we obtain an exception-free clique of size k+1. -/
theorem some_scale (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (err : (k : ℚ)*(3*δ) ≤ ε*γ)
    (exclude : ∀ A : Finset X, Good M ι t E A → A.card = k+1 → False)
    (L H : ℕ → ℕ) (room : ∀ i < k, L i+H i ≤ t)
    (cost : ∀ i < k, L i+H i+Fintype.card Q+v.length ≤ L (i+1)) :
    ∃ i < k, Avoid M ι r (L i) (H i) ε := by
  by_contra none
  have build (i : ℕ) (hi : i ≤ k) : Ready M ι t E (i+1) (L i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have e := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi : ((i+1 : ℕ) : ℚ) ≤ k) (by positivity : (0 : ℚ) ≤ 3*δ)).trans err
      exact grow core sc hr hg row symm e (room i hi) (ih (by omega))
        (fun h => none ⟨i, hi, h⟩) (cost i hi)
  obtain ⟨A, size, good, _⟩ := build k le_rfl (π M.start)
  exact exclude A good size

omit [Fintype Q] [DecidableEq X] in
theorem exclude_of_mass
    (test : ∀ A : Finset X, Good M ι t E A →
      A.card*(mass r S-5*δ) ≤ mass r (univ : Finset X) + A.card^2*γ)
    (large : mass r (univ : Finset X)+((k : ℚ)+1)^2*γ < ((k : ℚ)+1)*(mass r S-5*δ)) :
    ∀ A : Finset X, Good M ι t E A → A.card = k+1 → False := by
  intro A good size
  have h := test A good
  rw [size, Nat.cast_add, Nat.cast_one] at h
  exact large.not_ge h

omit [Fintype Q] in
theorem initial (core : Core M ι π v) {z : X} (large : ε < mass r (graph M ι s z)) :
    ¬Avoid M ι r 0 s ε := by
  intro h
  obtain ⟨f, ⟨w, hw, eq⟩, low⟩ := h z
  have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
  subst w
  have ident : f = id := funext fun x => core.inj (eq x).symm
  rw [ident, image_id, inter_univ] at low
  exact large.not_ge low

/-- If the covering bound rules out a 4-clique, neighborhoods can be nearly avoided
at one of two timestamps. Only a single-vertex degree lower bound is used for the first merge. -/
theorem quarter (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (test : ∀ A : Finset X, Good M ι t E A →
      A.card*(mass r S-5*δ) ≤ mass r (univ : Finset X) + A.card^2*γ)
    (large : mass r (univ : Finset X)+16*γ < 4*(mass r S-5*δ))
    (err : 9*δ ≤ ε*γ) {u b h : ℕ} {z : X}
    (degree : 3*δ < mass r (graph M ι u z)*γ)
    (first : u+Fintype.card Q+v.length ≤ ℓ)
    (second : ℓ+s+Fintype.card Q+v.length ≤ b) (last : b+h ≤ t) :
    Avoid M ι r ℓ s ε ∨ Avoid M ι r b h ε := by
  have no := exclude_of_mass (k := 3) test (by norm_num; linarith only [large])
  have begin₁ := initial (r := r) (ε := 3*δ/γ) core ((div_lt_iff₀ hg).mpr degree)
  have two : Ready M ι t E 2 ℓ :=
    grow core sc hr hg row symm (by rw [div_mul_cancel₀ _ hg.ne', Nat.cast_one, one_mul])
      (by omega) start begin₁ (by omega)
  by_cases early : Avoid M ι r ℓ s ε
  · exact Or.inl early
  right
  by_contra late
  have three := grow core sc hr hg row symm
    (by norm_num; linarith only [hd, err]) (by omega) two early second
  have four := grow core sc hr hg row symm
    (by norm_num; linarith only [err]) last three late le_rfl
  obtain ⟨A, size, good, _⟩ := four z
  exact no A good size

omit [Fintype Q] in
/-- The size of the avoided neighborhood yields the image contraction achieved by the same word. -/
theorem Avoid.rank (a : Avoid M ι r ℓ s ε) (hr : 0 ≤ r) (z : X) :
    ∃ (f : X → X) (w : List α), w.length ≤ ℓ ∧
      (∀ x, M.evalFrom (ι x) w = ι (f x)) ∧
      mass r (univ.image f) + mass r (graph M ι s z) ≤ mass r (univ : Finset X) + ε := by
  obtain ⟨f, ⟨w, hw, real⟩, loss⟩ := a z
  have le := mass_mono hr (subset_univ (graph M ι s z ∪ univ.image f))
  exact ⟨f, w, hw, real, by linarith only [loss, le, mass_union r (graph M ι s z) (univ.image f)]⟩

section Scales

/-- Prefix length required for transport cost D, initial time u, and multiplier h. -/
def clock (D u h i : ℕ) := (u+D) * ∑ j ∈ range i, (h+1)^j

theorem clock_succ (D u h i : ℕ) :
    clock D u h (i+1) = clock D u h i + (u+h*clock D u h i) + D := by
  unfold clock
  rw [sum_range_succ']
  simp_rw [pow_succ, ← sum_mul]
  ring

theorem clock_exact (D u h k : ℕ) :
    h*clock D u h k + (u+D) = (u+D)*(h+1)^k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    rw [clock_succ, pow_succ, ← mul_assoc, ← ih]
    ring

/-- Minimum prefix length when each time is at least u+h*L i and D is reserved for each transport step. -/
theorem clock_minimal {D u h : ℕ} {L H : ℕ → ℕ}
    (scale : ∀ i < k, u+h*L i ≤ H i) (cost : ∀ i < k, L i+H i+D ≤ L (i+1)) :
    clock D u h k ≤ L k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have lower := ih (fun i hi => scale i (by omega)) (fun i hi => cost i (by omega))
    rw [clock_succ]
    have step := Nat.mul_le_mul_left h lower
    exact le_trans (by have := scale k (by omega); omega) (cost k (by omega))

/-- Choose the neighborhood time to grow at a fixed factor of the prefix length.
If the initial time has sufficient degree, the prefix length bound at which avoidance succeeds is positive. -/
theorem geometric (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (err : (k : ℚ)*(3*δ) ≤ ε*γ)
    (exclude : ∀ A : Finset X, Good M ι t E A → A.card = k+1 → False)
    {u h : ℕ} {z : X} (degree : ε < mass r (graph M ι u z))
    (time : clock (Fintype.card Q+v.length) u h k ≤ t+(Fintype.card Q+v.length)) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ+(u+h*ℓ) ≤ t ∧ u+(Fintype.card Q+v.length) ∣ ℓ ∧
      Avoid M ι r ℓ (u+h*ℓ) ε := by
  let L := clock (Fintype.card Q+v.length) u h
  have mono : Monotone L := by
    apply monotone_nat_of_le_succ
    intro i
    unfold L
    rw [clock_succ]
    omega
  have room (i : ℕ) (hi : i < k) : L i+(u+h*L i) ≤ t := by
    have next := (mono hi).trans time
    change clock _ _ _ (i+1) ≤ _ at next
    rw [clock_succ] at next
    exact Nat.le_of_add_le_add_right next
  obtain ⟨i, hi, avoid⟩ := some_scale core sc hr hd hg row symm err exclude L
    (fun i => u+h*L i) room (fun i _ => by unfold L; rw [clock_succ]; omega)
  refine ⟨L i, ?_, room i hi, dvd_mul_right _ _, avoid⟩
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero, mul_zero, add_zero] at avoid
  exact initial core degree avoid

variable [DecidableEq Q] {B d j : ℕ}

omit [Fintype X] [DecidableEq X] in
/-- Split a word into blocks of length B. The number of points lost on a subset
is at most the number lost when applying the same word to all states. -/
theorem block_loss (one : ∀ w : List α, w.length ≤ B →
    Fintype.card Q ≤ (states M w).card + d)
    (A : Finset Q) (w : List α) (hw : w.length ≤ B*j) :
    A.card ≤ (run M A w).card + j*d := by
  induction j generalizing A w with
  | zero =>
    simp at hw
    subst w
    simp [run]
  | succ j ih =>
    have first : A.card ≤ (run M A (w.take B)).card + d :=
      loss_of_univ (f := fun q => M.evalFrom q (w.take B))
        (one (w.take B) (by simp)) A
    have rest := ih (run M A (w.take B)) (w.drop B) (by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hw
      omega)
    rw [← run_append, List.take_append_drop] at rest
    rw [Nat.succ_mul]
    omega

/-- Whichever stage achieves avoidance, split the resulting word into blocks of length B.
If a word of j blocks loses mass at least j*p, some word of length at most B loses mass at least p. -/
theorem short_loss (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (err : (k : ℚ)*(3*δ) ≤ ε*γ)
    (exclude : ∀ A : Finset X, Good M ι t E A → A.card = k+1 → False)
    {u h : ℕ} {z : X} {p : ℚ} (degree : ε < mass r (graph M ι u z))
    (time : clock (Fintype.card Q+v.length) u h k ≤ t+(Fintype.card Q+v.length))
    (base : B = u+(Fintype.card Q+v.length))
    (density : ∀ j : ℕ, 0 < j → B*j+(u+h*(B*j)) ≤ t →
      ∃ x, (j : ℚ)*p+ε ≤ mass r (graph M ι (u+h*(B*j)) x)) :
    ∃ w : List α, w.length ≤ B ∧ p ≤ r * (↑(Fintype.card Q - (states M w).card) : ℚ) := by
  obtain ⟨ℓ, pos, room, mult, avoid⟩ :=
    geometric core sc hr hd hg row symm err exclude degree time
  rw [← base] at mult
  obtain ⟨j, rfl⟩ := mult
  have jp : 0 < j := Nat.pos_of_mul_pos_left pos
  obtain ⟨x, close⟩ := density j jp room
  obtain ⟨f, w, hw, real, gain⟩ := avoid.rank hr x
  obtain ⟨a, best⟩ := minimum M B
  let d := Fintype.card Q - (states M a).card
  have one (b : List α) (hb : b.length ≤ B) : Fintype.card Q ≤ (states M b).card + d := by
    have := best.low b hb
    unfold d
    omega
  have cost := block_loss one (univ.image ι) w hw
  have eq : run M (univ.image ι) w = (univ.image f).image ι := by
    simp only [run, image_image, Function.comp_def, real]
  rw [eq, card_image_of_injective _ core.inj, card_image_of_injective _ core.inj] at cost
  have loss : mass r (univ : Finset X) ≤ mass r (univ.image f) + (j:ℚ)*(r*d) := by
    have h₀ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr cost) hr
    rw [Nat.cast_add, Nat.cast_mul] at h₀
    unfold mass
    linarith only [h₀]
  refine ⟨a, best.short, ?_⟩
  change p ≤ r*d
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℚ) by positivity)
  linarith only [close, gain, loss]

theorem clock_bound (D u h k : ℕ) :
    clock D u h (k+1) ≤ (u+D)*(h+2)^k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    rw [clock_succ, pow_succ, ← mul_assoc]
    have one : 1 ≤ (h+2)^k := Nat.one_le_pow k (h+2) (by omega)
    have low := Nat.mul_le_mul_left (u+D) one
    linarith only [low, ih, Nat.mul_le_mul_left h ih]

/-- Case where the lower bound on maximum degree grows linearly with time.
If there is no exception-free (k+2)-clique, a time condition corresponding to the k-th power
of the multiplier h gives a lower bound on the number of points lost within the first B steps. -/
theorem linear_degree (core : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hg : 0 < γ)
    (row : ∀ x, mass r (E x)*γ ≤ 3*δ)
    (symm : ∀ x y, y ∈ graph M ι t x → x ∈ graph M ι t y → y ∈ E x → x ∈ E y)
    (err : ((k : ℚ)+1)*(3*δ) ≤ ε*γ)
    (exclude : ∀ A : Finset X, Good M ι t E A → A.card = k+2 → False)
    {u h : ℕ} {z : X} {β : ℚ} (degree : ε < mass r (graph M ι u z))
    (base : B = u+(Fintype.card Q+v.length))
    (time : B*(h+2)^k ≤ t+(Fintype.card Q+v.length))
    (slope : ∀ s : ℕ, u ≤ s → s ≤ t →
      ∃ x, ε+β*((s:ℚ)-u) ≤ mass r (graph M ι s x)) :
    ∃ w : List α, w.length ≤ B ∧
      β*h*B ≤ r * (↑(Fintype.card Q - (states M w).card) : ℚ) := by
  have le := clock_bound (Fintype.card Q+v.length) u h k
  rw [← base] at le
  refine short_loss (k := k+1) core sc hr hd hg row symm (by push_cast; exact err)
    exclude degree (le.trans time) base ?_
  intro j _ room
  obtain ⟨x, hx⟩ := slope (u+h*(B*j)) (by omega) (by omega)
  refine ⟨x, ?_⟩
  push_cast at hx
  linarith only [hx]

end Scales

end CernyCliqueGrowth
