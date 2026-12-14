module

public import Cerny.Canonical
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Preimages Moving Up Through Weight Layers

Assign each vertex a positive integer weight, where a single letter's residual is a shift of 0 or 1.
Track the member count in each layer and fill the preimage from the top layer downward.
-/

@[expose] public section

namespace CernyLayers

open Finset CernyMass

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable {M : DFA α Q} {p : Q → ℕ} {h i j : ℕ} {S : Finset Q} {x y : Q}

/-- Preimage, with words written in the order read by the DFA. -/
def back (M : DFA α Q) (w : List α) (S : Finset Q) : Finset Q :=
  univ.filter fun x => M.evalFrom x w ∈ S

@[simp] theorem mem_back {w : List α} : x ∈ back M w S ↔ M.evalFrom x w ∈ S := by
  simp [back]

@[simp] theorem back_nil (M : DFA α Q) (S : Finset Q) : back M [] S = S := by
  ext; simp

theorem back_append (M : DFA α Q) (u v : List α) (S : Finset Q) :
    back M (u ++ v) S = back M u (back M v S) := by
  ext; simp [DFA.evalFrom_of_append]

/-- Number of member vertices in layer i. -/
def count (p : Q → ℕ) (S : Finset Q) (i : ℕ) := (S.filter fun x => p x = i).card

def size (p : Q → ℕ) := count p univ

def below (p : Q → ℕ) (i : ℕ) := (univ.filter fun x => p x < i).card

omit [DecidableEq Q] in
theorem count_le (p : Q → ℕ) (S : Finset Q) (i : ℕ) : count p S i ≤ size p i :=
  card_le_card fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩

omit [Fintype Q] [DecidableEq Q] in
theorem absent (hx : p x = i) (hn : count p S i = 0) : x ∉ S := by
  intro h
  exact Nat.ne_of_gt (card_pos.mpr ⟨x, mem_filter.mpr ⟨h, hx⟩⟩) hn

omit [DecidableEq Q] in
theorem present (hx : p x = i) (hn : count p S i = size p i) : x ∈ S := by
  have sub : S.filter (fun z => p z = i) ⊆ univ.filter (fun z => p z = i) :=
    fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  have eq := eq_of_subset_of_card_le sub (ge_of_eq hn)
  have hm : x ∈ S.filter (fun z => p z = i) := eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hx⟩
  exact (mem_filter.mp hm).1

theorem below_succ (p : Q → ℕ) (i : ℕ) : below p (i+1) = below p i + size p i := by
  have h : (univ.filter fun z => p z < i+1) =
      (univ.filter fun z => p z < i) ∪ (univ.filter fun z => p z = i) := by
    ext; simp; omega
  unfold below size count
  rw [h, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hl he => (mem_filter.mp hl).2.ne (mem_filter.mp he).2

omit [DecidableEq Q] in
theorem below_one (hp : ∀ x, 0 < p x) : below p 1 = 0 := by
  exact card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx =>
    (show 1 ≤ p x from hp x).not_gt (mem_filter.mp hx).2

theorem below_top (hp : ∀ x, p x ≤ h) : below p h + size p h = Fintype.card Q := by
  rw [← below_succ, below, filter_true_of_mem (fun x _ => Nat.lt_succ_of_le (hp x)), card_univ]

def Bound (M : DFA α Q) (b : ℕ) : Prop :=
  ∃ (q : Q) (w : List α), w.length ≤ b ∧ ∀ x, M.evalFrom x w = q

/-- Any configuration c can reach configuration d via preimages in at most b steps. -/
def Run (M : DFA α Q) (p : Q → ℕ) (c d : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ S, count p S = c → ∃ w : List α, w.length ≤ b ∧ count p (back M w S) = d

variable {b b' : ℕ} {c d e : ℕ → ℕ}

theorem Run.refl (M : DFA α Q) (p : Q → ℕ) (c : ℕ → ℕ) : Run M p c c 0 :=
  fun S h => ⟨[], le_rfl, by simpa using h⟩

theorem Run.mono (r : Run M p c d b) (le : b ≤ b') : Run M p c d b' := by
  intro S h
  obtain ⟨w, hw, hd⟩ := r S h
  exact ⟨w, hw.trans le, hd⟩

theorem Run.trans (r : Run M p c d b) (r' : Run M p d e b') :
    Run M p c e (b + b') := by
  intro S h
  obtain ⟨u, hu, hd⟩ := r S h
  obtain ⟨v, hv, he⟩ := r' _ hd
  exact ⟨v ++ u, by rw [List.length_append]; omega, by rw [back_append]; exact he⟩

omit [Fintype Q] [DecidableEq Q] in
/-- Along a word that changes membership, some letter crosses the boundary. -/
theorem exit_letter {A : α → Prop} {U : Q → Prop} {w : List α}
    (hw : ∀ a ∈ w, A a) (hx : U x) (hy : ¬ U (M.evalFrom x w)) :
    ∃ (z : Q) (a : α), U z ∧ A a ∧ ¬ U (M.step z a) := by
  induction w generalizing x with
  | nil => exact (hy hx).elim
  | cons a w ih =>
    by_cases h : U (M.step x a)
    · exact ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) h hy
    · exact ⟨x, a, hx, hw a (by simp), h⟩

omit [Fintype Q] in
/-- If every vertex in U can exit U, the waiting time inside U is at most |U|. -/
theorem short_exit (M : DFA α Q) (A : α → Prop) (U : Finset Q)
    (hex : ∀ z ∈ U, ∃ w : List α, (∀ a ∈ w, A a) ∧ M.evalFrom z w ∉ U) (x : Q) :
    ∃ w : List α, w.length ≤ U.card ∧ (∀ a ∈ w, A a) ∧ M.evalFrom x w ∉ U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hx : x ∈ U
    · obtain ⟨w, hw, he⟩ := hex x hx
      obtain ⟨z, a, hz, ha, ho⟩ := exit_letter (U := fun y => y ∈ U) hw hx he
      have he' : ∀ y ∈ U.erase z, ∃ v : List α, (∀ u ∈ v, A u) ∧ M.evalFrom y v ∉ U.erase z := by
        intro y hy
        obtain ⟨v, hv, h⟩ := hex y (mem_of_mem_erase hy)
        exact ⟨v, hv, fun H => h (mem_of_mem_erase H)⟩
      obtain ⟨v, hv, hA, hv'⟩ := ih _ (erase_ssubset hz) he'
      have lt := card_lt_card (erase_ssubset hz)
      by_cases hz' : M.evalFrom x v = z
      · refine ⟨v ++ [a], by simp; omega, ?_, by simpa [hz'] using ho⟩
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hA _ h
        · rwa [List.mem_singleton.mp h]
      exact ⟨v, hv.trans lt.le, hA, fun h => hv' (mem_erase.mpr ⟨hz', h⟩)⟩
    · exact ⟨[], Nat.zero_le _, by simp, hx⟩

/-- Operations on the top layer may permute vertices within lower layers. -/
def Local (M : DFA α Q) (p : Q → ℕ) (h i : ℕ) (a : α) : Prop :=
  Function.Injective (transition M a) ∧ (∀ z, p (M.step z a) = p z) ∧
    (i < h → ∀ z, p z ≠ i → M.step z a = z)

def Mobile (M : DFA α Q) (p : Q → ℕ) (h : ℕ) : Prop :=
  ∀ i ≤ h, ∀ x y, p x = i → p y = i →
    ∃ w, (∀ a ∈ w, Local M p h i a) ∧ M.evalFrom x w = y

omit [DecidableEq Q] in
theorem local_word {w : List α} (hw : ∀ a ∈ w, Local M p h i a) :
    Function.Bijective (fun z => M.evalFrom z w) ∧
    (∀ z, p (M.evalFrom z w) = p z) ∧
    (i < h → ∀ z, p z ≠ i → M.evalFrom z w = z) := by
  induction w with
  | nil => exact ⟨Function.bijective_id, fun _ => rfl, fun _ _ _ => rfl⟩
  | cons a w ih =>
    obtain ⟨hi, he, hf⟩ := hw a (by simp)
    obtain ⟨hw', he', hf'⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    refine ⟨hw'.comp ⟨hi, Finite.injective_iff_surjective.mp hi⟩, ?_, ?_⟩
    · exact fun z => (he' _).trans (he z)
    · intro hlt z hz
      rw [DFA.evalFrom_cons, hf hlt z hz, hf' hlt z hz]

theorem count_local {w : List α} (hw : ∀ a ∈ w, Local M p h i a) (S : Finset Q) :
    count p (back M w S) = count p S := by
  obtain ⟨hb, he, -⟩ := local_word hw
  funext j
  apply card_bij (fun x _ => M.evalFrom x w)
  · intro z hz
    simpa [he] using hz
  · exact fun _ _ _ _ h => hb.1 h
  · intro z hz
    obtain ⟨x, rfl⟩ := hb.2 z
    exact ⟨x, by simpa [he] using hz, rfl⟩

theorem mem_local {w : List α} (hw : ∀ a ∈ w, Local M p h i a)
    (hi : i < h) (hx : p x ≠ i) : x ∈ back M w S ↔ x ∈ S := by
  rw [mem_back, (local_word hw).2.2 hi x hx]

theorem Mobile.outside (H : Mobile M p h) (hi : i ≤ h) (hx : p x = i)
    (hc : count p S i < size p i) :
    ∃ w : List α, w.length ≤ count p S i ∧ (∀ a ∈ w, Local M p h i a) ∧ x ∉ back M w S := by
  have hex : ∃ y, p y = i ∧ y ∉ S := by
    by_contra! h
    apply hc.not_ge
    exact card_le_card fun y hy => mem_filter.mpr
      ⟨h y (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  obtain ⟨y, hy, hny⟩ := hex
  let U := S.filter fun z => p z = i
  have he : ∀ z ∈ U, ∃ w, (∀ a ∈ w, Local M p h i a) ∧ M.evalFrom z w ∉ U := by
    intro z hz
    obtain ⟨w, hw, he⟩ := H i hi z y (mem_filter.mp hz).2 hy
    exact ⟨w, hw, fun h => hny (he ▸ (mem_filter.mp h).1)⟩
  obtain ⟨w, hl, hw, hn⟩ := short_exit M _ U he x
  exact ⟨w, hl, hw, fun h => hn (mem_filter.mpr
    ⟨mem_back.mp h, ((local_word hw).2.1 x).trans hx⟩)⟩

theorem Mobile.inside (H : Mobile M p h) (hi : i ≤ h) (hx : p x = i)
    (hc : 0 < count p S i) :
    ∃ w : List α, w.length ≤ size p i - count p S i ∧
      (∀ a ∈ w, Local M p h i a) ∧ x ∈ back M w S := by
  let U := univ.filter fun z => p z = i
  let V := S.filter fun z => p z = i
  have hv : V ⊆ U := fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  obtain ⟨y, hy⟩ := card_pos.mp hc
  have he : ∀ z ∈ U \ V, ∃ w, (∀ a ∈ w, Local M p h i a) ∧ M.evalFrom z w ∉ U \ V := by
    intro z hz
    obtain ⟨w, hw, he⟩ := H i hi z y (mem_filter.mp (mem_sdiff.mp hz).1).2 (mem_filter.mp hy).2
    exact ⟨w, hw, fun h => (mem_sdiff.mp h).2 (he.symm ▸ hy)⟩
  obtain ⟨w, hl, hw, hn⟩ := short_exit M _ _ he x
  rw [card_sdiff_of_subset hv] at hl
  refine ⟨w, hl, hw, mem_back.mpr ?_⟩
  by_contra h
  exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ((local_word hw).2.1 x).trans hx⟩,
    fun ht => h (mem_filter.mp ht).1⟩)

/-! ## Computing Layer Count Changes from Letter Residuals -/

def unit (i j : ℕ) := if i = j then 1 else 0

def mark (S : Finset Q) (x : Q) := if x ∈ S then 1 else 0

/-- t = r is a pure swap permutation, t = s is a direct merge, and the remaining case is a merge with a swap. -/
def Law (M : DFA α Q) (p : Q → ℕ) (a : α) (i : ℕ) (s t r : Q) : Prop :=
  ∀ (S : Finset Q) j,
    count p (back M [a] S) j + mark S r * unit 1 j +
      mark S s * unit i j + mark S t * unit (i+1) j =
    count p S j + mark S t * unit 1 j + mark S t * unit i j +
      mark S s * unit (i+1) j

variable {a : α} {s t r : Q}

theorem law_of_pointwise (H : ∀ y j,
    incoming (fun x => unit (p x) j) (transition M a) y +
      (if y = r then unit 1 j else 0) + (if y = s then unit i j else 0) +
      (if y = t then unit (i+1) j else 0) =
    unit (p y) j + (if y = t then unit 1 j else 0) + (if y = t then unit i j else 0) +
      (if y = s then unit (i+1) j else 0)) : Law M p a i s t r := by
  intro S j
  have he := sum_congr (s₁ := S) rfl (fun y _ => H y j)
  have ec (U : Finset Q) : (∑ y ∈ U, unit (p y) j) = count p U j := by
    unfold unit count
    rw [← sum_filter]
    simp
  simp only [sum_add_distrib, incoming, fiber, sum_fiberwise_eq_sum_filter, sum_ite_eq'] at he
  simp only [ec] at he
  simp only [mark, ite_mul, one_mul, zero_mul]
  exact he

theorem law_perm (hm : Move p (transition M a) s r) (hsr : s ≠ r)
    (hi : Function.Injective (transition M a)) : Law M p a (p s) s r r := by
  apply law_of_pointwise
  intro y j
  have hs := hm.perm hsr hi
  obtain ⟨z, rfl⟩ := Finite.injective_iff_surjective.mp hi y
  have hf : fiber (transition M a) (transition M a z) = {z} := by
    ext; simp [hi.eq_iff]
  have h := hm (transition M a z)
  simp only [incoming, hf, sum_singleton] at h ⊢
  by_cases he : transition M a z = s
  · simp [he, hsr] at h ⊢
    rw [h]
    omega
  by_cases hr : transition M a z = r
  · have hz : p z = p s := by simp [hr, Ne.symm hsr] at h; omega
    simp [hr, hz, hs, Ne.symm hsr]
    omega
  simp [he, hr] at h ⊢
  rw [h]

theorem law_merge (hm : Move p (transition M a) s r) (hp : ∀ z, 0 < p z)
    (hne : x ≠ y) (he : transition M a x = transition M a y) :
    Law M p a (p s) s (transition M a x) r ∧ p r = 1 ∧ s ≠ r ∧
    (transition M a x = s ∨ p (transition M a x) = p s + 1) := by
  obtain ⟨hr, hfr, hft, hw⟩ := hm.merge hp hne he
  have hsr : s ≠ r := by
    intro e
    have h := hm r
    simp [e, hfr, incoming, hr] at h
  have htr : transition M a x ≠ r := by
    intro e
    have hz : x ∈ fiber (transition M a) r := mem_fiber.mpr e
    rw [hfr] at hz
    simp at hz
  have ht : transition M a x = s ∨ p (transition M a x) = p s + 1 := by
    by_cases h : transition M a x = s
    · exact Or.inl h
    have H := hm (transition M a x)
    simp [incoming, hft, hne, h, htr] at H
    right; omega
  refine ⟨?_, hr, hsr, ht⟩
  apply law_of_pointwise
  intro z j
  by_cases e : z = r
  · subst z
    simp [hfr, Ne.symm hsr, Ne.symm htr, incoming, hr]
  by_cases f : z = transition M a x
  · subst z
    have hw' : unit (p x) j + unit (p y) j = unit 1 j + unit (p s) j := by
      rcases hw with h | h <;> rw [h.1, h.2]
      omega
    by_cases h : transition M a x = s
    · simp only [incoming, hft, sum_insert (notMem_singleton.mpr hne), sum_singleton,
        hw', htr, ite_true, ite_false]
      rw [h]
      simp only [ite_true]
      omega
    · simp only [incoming, hft, sum_insert (notMem_singleton.mpr hne), sum_singleton,
        hw', htr, h, ite_true, ite_false, ht.resolve_left h]
      omega
  have hc := hm.card_fibers hp hne he z
  obtain ⟨q, hq⟩ := card_eq_one.mp (show (fiber (transition M a) z).card = 1 by
    simpa [e, f] using hc)
  have hz := hm z
  simp only [incoming, hq, sum_singleton, e, f, ite_false] at hz ⊢
  by_cases h : z = s
  · simp [h] at hz ⊢
    rw [hz]; omega
  · simp [h] at hz ⊢
    rw [hz]

/-- Move between layers i and i+1; a permutation when t = r. -/
structure Link (M : DFA α Q) (p : Q → ℕ) (i : ℕ) where
  a : α
  s : Q
  t : Q
  r : Q
  ps : p s = i
  pt : p t = i+1
  miss : t = r ∨ (p r = 1 ∧ s ≠ r)
  law : Law M p a i s t r

/-- Direct merge into the top layer. -/
structure Direct (M : DFA α Q) (p : Q → ℕ) (h : ℕ) where
  a : α
  s : Q
  r : Q
  ps : p s = h
  pr : p r = 1
  law : Law M p a h s s r

/-- Moves are available between every pair of adjacent layers. -/
structure Tower (M : DFA α Q) (p : Q → ℕ) (h : ℕ) : Prop where
  pos : ∀ z, 0 < p z
  top : ∀ z, p z ≤ h
  mobile : Mobile M p h
  links : ∀ i, 1 ≤ i → i < h → Nonempty (Link M p i)

/-- Configuration with layer i increased by v vertices. -/
def addAt (c : ℕ → ℕ) (i v : ℕ) : ℕ → ℕ := fun j => c j + if i = j then v else 0

abbrev bump (c : ℕ → ℕ) (i : ℕ) := addAt c i 1

@[simp] theorem addAt_zero (c : ℕ → ℕ) (i : ℕ) : addAt c i 0 = c := by
  funext j; simp [addAt]

theorem bump_addAt (c : ℕ → ℕ) (i v : ℕ) :
    bump (addAt c i v) i = addAt c i (v+1) := by
  funext j; simp [bump, addAt]; split <;> omega

theorem bump_comm (c : ℕ → ℕ) (i j : ℕ) : bump (bump c i) j = bump (bump c j) i := by
  funext k; simp only [bump, addAt]; omega

omit [Fintype Q] [DecidableEq Q] in
theorem count_single (p : Q → ℕ) (x : Q) : count p {x} = bump 0 (p x) := by
  funext j
  simp [count, bump, addAt, filter_singleton]
  split <;> simp

theorem Link.transfers (L : Link M p i) (hs : L.s ∈ S) (ht : L.t ∉ S)
    (hr : L.r ∉ S) (hc : count p S = bump c i) :
    count p (back M [L.a] S) = bump c (i+1) := by
  funext j
  have he := L.law S j
  simp only [mark, hs, ht, hr, ite_true, ite_false, zero_mul, one_mul,
    hc, unit, bump, addAt] at he ⊢
  omega

theorem Law.feeds (L : Law M p a i s t r) (hs : s ∈ S) (ht : t ∈ S) (hr : r ∉ S) :
    count p (back M [a] S) = bump (count p S) 1 := by
  funext j
  have he := L S j
  simp only [mark, hs, ht, hr, ite_true, ite_false, zero_mul, one_mul,
    unit, bump, addAt] at he ⊢
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem other_absent (hs : s ∈ S) (hsr : s ≠ r) (he : p r = p s)
    (hc : count p S (p s) = 1) : r ∉ S := by
  intro hr
  have hlt := (one_lt_card (s := S.filter fun x => p x = p s)).mpr
    ⟨s, mem_filter.mpr ⟨hs, rfl⟩, r, mem_filter.mpr ⟨hr, he⟩, hsr⟩
  exact hlt.ne hc.symm

/-- Record the exceptional steps needed to avoid the missing vertex in extra. -/
theorem Link.slide (L : Link M p i) (H : Tower M p h) (hi : 1 ≤ i) (hl : i < h)
    (space : c (i+1) < size p (i+1)) {extra : ℕ}
    (safe : L.t = L.r ∨ c 1 = 0 ∨ (1 < i ∧ c 1 < size p 1 ∧ c 1 ≤ extra)) :
    Run M p (bump c i) (bump c (i+1))
      (c (i+1) + (size p i - (c i+1)) + extra + 1) := by
  intro S hc
  have ct : count p S (i+1) = c (i+1) := by simp [hc, bump, addAt]
  obtain ⟨u, hu, hu', ht⟩ := H.mobile.outside hl L.pt (ct ▸ space : count p S (i+1) < _)
  change u.length ≤ count p S (i+1) at hu
  rw [ct] at hu
  have cu := (count_local hu' S).trans hc
  have cs : count p (back M u S) i = c i + 1 := by simp [cu, bump, addAt]
  obtain ⟨v, hv, hv', hs⟩ := H.mobile.inside hl.le L.ps (show 0 < count p (back M u S) i by omega)
  let U := back M v (back M u S)
  have ct' : L.t ∉ U := fun e => ht ((mem_local hv' hl (by rw [L.pt]; omega)).mp e)
  have cu' : count p U = bump c i := (count_local hv' _).trans cu
  have prep : ∃ w : List α, w.length ≤ extra ∧ count p (back M w U) = bump c i ∧
      L.s ∈ back M w U ∧ L.t ∉ back M w U ∧ L.r ∉ back M w U := by
    by_cases hr : L.t = L.r
    · exact ⟨[], Nat.zero_le _, by rw [back_nil]; exact cu',
        by rw [back_nil]; exact hs, by rw [back_nil]; exact ct',
        by rw [back_nil, ← hr]; exact ct'⟩
    obtain ⟨pr, hsr⟩ := L.miss.resolve_left hr
    rcases safe.resolve_left hr with hz | ⟨hgt, hsp, hcost⟩
    · have hnr : L.r ∉ U := by
        by_cases hi' : i = 1
        · exact other_absent (p := p) (S := U) hs hsr (by rw [pr, L.ps, hi'])
            (by simp [cu', L.ps, hi', bump, addAt, hz])
        exact absent pr (by simp [cu', bump, addAt, hz, hi'])
      exact ⟨[], Nat.zero_le _, by rw [back_nil]; exact cu', by rw [back_nil]; exact hs,
        by rw [back_nil]; exact ct', by rw [back_nil]; exact hnr⟩
    · have cr : count p U 1 = c 1 := by simp [cu', bump, addAt, hgt.ne']
      obtain ⟨w, hw, hw', hw''⟩ := H.mobile.outside (hi.trans hl.le) pr
        (show count p U 1 < size p 1 by omega)
      exact ⟨w, hw.trans (cr.le.trans hcost), (count_local hw' _).trans cu',
        (mem_local hw' (hi.trans_lt hl) (by rw [L.ps]; omega)).mpr hs,
        fun e => ct' ((mem_local hw' (hi.trans_lt hl) (by rw [L.pt]; omega)).mp e), hw''⟩
  obtain ⟨w, hw, cw, hs', ht', hr'⟩ := prep
  refine ⟨[L.a] ++ w ++ v ++ u, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [back_append]
    exact L.transfers hs' ht' hr' cw

theorem Tower.nonempty (H : Tower M p h) (hi : 1 ≤ i) (hl : i < h) : 0 < size p i := by
  obtain ⟨L⟩ := H.links i hi hl
  exact card_pos.mpr ⟨L.s, mem_filter.mpr ⟨mem_univ _, L.ps⟩⟩

/-- Raise 1 vertex from layer 1 to the target layer through the empty lower layers in order. -/
theorem Tower.lift (H : Tower M p h) (hj : 1 ≤ j) (ht : j ≤ h)
    (hem : ∀ i, 1 ≤ i → i < j → c i = 0) (space : c j < size p j) :
    Run M p (bump c 1) (bump c j) (below p j + c j) := by
  induction j with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i; exact (Run.refl _ _ _).mono (Nat.zero_le _)
    have hi : 1 ≤ i := by omega
    have he := hem i hi (by omega)
    have hn := H.nonempty hi ht
    obtain ⟨L⟩ := H.links i hi ht
    have prev := ih hi (by omega) (fun j hj hji => hem j hj (by omega)) (he ▸ hn)
    have step := L.slide H hi ht space (extra := 0) (.inr (.inl (hem 1 le_rfl (by omega))))
    exact (prev.trans step).mono (by rw [below_succ]; omega)

/-! ## Triangular Numbers When Filling from the Top Down -/

def upper (p : Q → ℕ) (j : ℕ) : ℕ → ℕ := fun k => if j ≤ k then size p k else 0

/-- If all layers j and above are full, 1 vertex can be added to layer 1. -/
def Supply (M : DFA α Q) (p : Q → ℕ) (j : ℕ) : Prop :=
  ∀ c : ℕ → ℕ, (∀ k, j ≤ k → c k = size p k) → c 1 < size p 1 →
    Run M p c (bump c 1) (c 1 + 1)

omit [DecidableEq Q] in
theorem upper_succ (p : Q → ℕ) (j : ℕ) :
    addAt (upper p (j+1)) j (size p j) = upper p j := by
  funext k
  by_cases he : j = k
  · subst k; simp [addAt, upper]
  simp only [addAt, upper, he, ite_false, add_zero]
  split_ifs <;> omega

omit [DecidableEq Q] in
theorem upper_one (hp : ∀ x, 0 < p x) : upper p 1 = size p := by
  funext i
  by_cases hi : 1 ≤ i
  · simp [upper, hi]
  have hn : size p i = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx =>
    hi ((mem_filter.mp hx).2 ▸ hp x)
  simp [upper, hn]

omit [DecidableEq Q] in
theorem upper_last (hp : ∀ x, p x ≤ h) : upper p (h+1) = 0 := by
  funext i
  by_cases hi : h+1 ≤ i
  · have hn : size p i = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Nat.not_lt_of_ge (hp x)) ((mem_filter.mp hx).2.symm ▸ hi)
    simp [upper, hn]
  simp [upper, hi]

theorem fill_step (H : Tower M p h) (supply : Supply M p j) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ h) (v : ℕ) (hv : v < size p i) :
    Run M p (addAt (upper p (i+1)) i v) (addAt (upper p (i+1)) i (v+1))
      (below p i + v + 1) := by
  rw [← bump_addAt]
  let c := addAt (upper p (i+1)) i v
  have hem (k : ℕ) (_ : 1 ≤ k) (hk : k < i) : c k = 0 := by
    simp [c, addAt, upper, hk.ne', show ¬ i+1 ≤ k by omega]
  have full (k : ℕ) (hk : j ≤ k) : c k = size p k := by
    simp [c, addAt, upper, show i+1 ≤ k by omega, show i ≠ k by omega]
  have eq : c i = v := by simp [c, addAt, upper]
  by_cases h : i = 1
  · subst i
    exact (supply c full (eq ▸ hv)).mono (by omega)
  have hz := hem 1 le_rfl (by omega)
  have hn := H.nonempty (i := 1) le_rfl (by omega)
  have first := supply c full (hz ▸ hn)
  have second := H.lift hi (by omega) hem (eq ▸ hv)
  exact (first.trans second).mono (by omega)

theorem fill_level (H : Tower M p h) (supply : Supply M p j)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ h) :
    ∃ b, Run M p (upper p (i+1)) (upper p i) b ∧
      2*b + below p i * (below p i + 1) ≤ below p (i+1) * (below p (i+1) + 1) := by
  have aux (v : ℕ) (hv : v ≤ size p i) :
      ∃ b, Run M p (upper p (i+1)) (addAt (upper p (i+1)) i v) b ∧
        2*b + below p i * (below p i + 1) ≤ (below p i+v) * (below p i+v+1) := by
    induction v with
    | zero => exact ⟨0, by rw [addAt_zero]; exact Run.refl _ _ _, by simp⟩
    | succ v ih =>
      obtain ⟨b, r, hb⟩ := ih (by omega)
      exact ⟨_, r.trans (fill_step H supply hi hij hj v hv), by nlinarith⟩
  simpa only [upper_succ, below_succ] using aux (size p i) le_rfl

theorem fill_below (H : Tower M p h) (supply : Supply M p j) (hj : j ≤ h)
    (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ b, Run M p (upper p i) (size p) b ∧ 2*b ≤ below p i * (below p i+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      exact ⟨0, by rw [upper_one H.pos]; exact Run.refl _ _ _, by simp⟩
    obtain ⟨b, r, hb⟩ := ih (by omega) (by omega)
    obtain ⟨d, s, hd⟩ := fill_level H supply (i := i) (by omega) hij hj
    exact ⟨_, s.trans r, by omega⟩

theorem repeat_steps (f : ℕ → ℕ → ℕ) (k : ℕ) (hl : i ≤ j)
    (step : ∀ v, i ≤ v → v < j → Run M p (f v) (f (v+1)) k) :
    Run M p (f i) (f j) ((j-i)*k) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa using Run.refl M p (f 0)
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; simpa using Run.refl M p (f (j+1))
    have hi : i ≤ j := by omega
    have r := ih hi (fun v h1 h2 => step v h1 (by omega))
    rw [show j+1-i = (j-i)+1 by omega, Nat.succ_mul]
    exact r.trans (step j hi (by omega))

def pool (i v : ℕ) := addAt 0 i v

omit [DecidableEq Q] in
theorem pool_top (hp : ∀ x, p x ≤ h) : pool h (size p h) = upper p h := by
  simpa only [upper_last hp, pool] using upper_succ p h

/-! ## Quadratic Upper Bound via Direct Merges -/

theorem Direct.feed (D : Direct M p h) (H : Tower M p h) (hh : 1 < h)
    (ht : 0 < c h) (hr : c 1 < size p 1) :
    Run M p c (bump c 1) (size p h - c h + c 1 + 1) := by
  intro S hc
  obtain ⟨u, hu, hu', hs⟩ := H.mobile.inside le_rfl D.ps (show 0 < count p S h by rw [hc]; exact ht)
  have cu := (count_local hu' S).trans hc
  obtain ⟨v, hv, hv', hnr⟩ := H.mobile.outside hh.le D.pr
    (show count p (back M u S) 1 < size p 1 by rw [cu]; exact hr)
  have hs' := (mem_local hv' hh (x := D.s) (by rw [D.ps]; omega)).mpr hs
  refine ⟨[D.a] ++ v ++ u, ?_, ?_⟩
  · rw [hc] at hu
    rw [cu] at hv
    simp only [List.length_append, List.length_singleton]; omega
  · rw [back_append, back_append, D.law.feeds hs' hs' hnr, count_local hv', cu]

theorem Direct.supply (D : Direct M p h) (H : Tower M p h) (hh : 1 < h) : Supply M p h := by
  intro c full hs
  have hc := full h le_rfl
  have ht : 0 < size p h := card_pos.mpr ⟨D.s, mem_filter.mpr ⟨mem_univ _, D.ps⟩⟩
  exact (D.feed H hh (c := c) (by omega) hs).mono (by omega)

theorem Direct.raise (D : Direct M p h) (H : Tower M p h) (hh : 1 < h)
    {v : ℕ} (hv : 0 < v) (space : v < size p h) :
    Run M p (pool h v) (pool h (v+1)) (Fintype.card Q+1) := by
  have hn := H.nonempty le_rfl hh
  have h1 : pool h v 1 = 0 := by simp [pool, addAt, hh.ne']
  have ht : pool h v h = v := by simp [pool, addAt]
  have r := D.feed H hh (c := pool h v) (by omega) (by omega)
  have s := H.lift (c := pool h v) hh.le le_rfl
    (fun i _ hi => by simp [pool, addAt, hi.ne']) (by omega)
  have eq : bump (pool h v) h = pool h (v+1) := bump_addAt _ _ _
  rw [← eq]
  have bound := below_top H.top
  exact (r.trans s).mono (by omega)

/-- On the first step, the starting singleton itself can be chosen. -/
def Start (M : DFA α Q) (p : Q → ℕ) (x : Q) (c : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ w : List α, w.length ≤ k ∧ count p (back M w {x}) = c

theorem Start.trans (r : Start M p x c b) (s : Run M p c d b') :
    Start M p x d (b + b') := by
  obtain ⟨u, hu, hc⟩ := r
  obtain ⟨v, hv, hd⟩ := s _ hc
  exact ⟨v ++ u, by rw [List.length_append]; omega, by rw [back_append]; exact hd⟩

theorem Start.mono (r : Start M p x c b) (le : b ≤ b') : Start M p x c b' := by
  obtain ⟨u, hu, hc⟩ := r
  exact ⟨u, hu.trans le, hc⟩

theorem Start.finish (r : Start M p x (size p) b) : Bound M b := by
  obtain ⟨w, hw, hd⟩ := r
  refine ⟨x, w, hw, fun y => ?_⟩
  have hy : y ∈ back M w {x} := present rfl (congrFun hd (p y))
  simpa using hy

theorem Direct.first (D : Direct M p h) (H : Tower M p h) (hh : 1 < h)
    (hk : 2 ≤ size p h) :
    Start M p D.s (pool h 2) (below p h + 2) := by
  have h0 : count p {D.s} = pool h 1 := by rw [count_single, D.ps]; rfl
  have initial : Start M p D.s (bump (pool h 1) 1) 1 := by
    have hr : D.r ∉ ({D.s} : Finset Q) := by
      intro he
      have hc := congrArg p (mem_singleton.mp he)
      rw [D.pr, D.ps] at hc
      omega
    have hs := mem_singleton_self D.s
    exact ⟨[D.a], le_rfl, by rw [D.law.feeds hs hs hr, h0]⟩
  have ht : pool h 1 h = 1 := by simp [pool, addAt]
  have s := H.lift (c := pool h 1) hh.le le_rfl
    (fun i _ hi => by simp [pool, addAt, hi.ne']) (by omega)
  have eq : bump (pool h 1) h = pool h 2 := bump_addAt _ _ _
  rw [← eq]
  exact (initial.trans s).mono (by omega)

theorem Direct.fill_top (D : Direct M p h) (H : Tower M p h) (hh : 1 < h) :
    Start M p D.s (upper p h) ((size p h - 1)*Fintype.card Q) := by
  rw [← pool_top H.top]
  have ht : 0 < size p h := card_pos.mpr ⟨D.s, mem_filter.mpr ⟨mem_univ _, D.ps⟩⟩
  by_cases hk : size p h = 1
  · exact ⟨[], Nat.zero_le _, by rw [back_nil, count_single, D.ps, hk]; rfl⟩
  have hk' : 2 ≤ size p h := by omega
  have steps := repeat_steps (pool h) (Fintype.card Q+1) hk'
    (fun _ hu hv => D.raise H hh (by omega) hv)
  refine ((D.first H hh hk').trans steps).mono ?_
  have hn := below_top H.top
  rw [show size p h - 1 = (size p h - 2)+1 by omega, Nat.succ_mul, Nat.mul_add]
  omega

theorem quadratic {n a k b : ℕ} (h1 : 1 ≤ a) (h2 : 1 ≤ k) (hn : n = a+k)
    (hb : 2*b ≤ a*(a+1)) :
    (k-1)*n + b ≤ (n-1)^2 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le h2
  rw [show n-1 = 1+u+v by omega, show k-1 = v by omega]
  nlinarith

/-- If the highest merge is direct, the Cerny conjecture upper bound holds regardless of height. -/
theorem Direct.short_reset (D : Direct M p h) (H : Tower M p h) (hh : 1 < h) :
    Bound M ((Fintype.card Q - 1)^2) := by
  obtain ⟨b, r, hb⟩ := fill_below H (D.supply H hh) le_rfl hh.le le_rfl
  have ha : 1 ≤ below p h :=
    card_pos.mpr ⟨D.r, mem_filter.mpr ⟨mem_univ _, D.pr ▸ hh⟩⟩
  have hk : 1 ≤ size p h := card_pos.mpr ⟨D.s, mem_filter.mpr ⟨mem_univ _, D.ps⟩⟩
  exact (((D.fill_top H hh).trans r).mono (quadratic ha hk (below_top H.top).symm hb)).finish

/-! ## Delayed Merge into the Top Layer -/

/-- Configuration with v vertices in layer i, u vertices in top layer i+1, and empty elsewhere. -/
def pair (i v u : ℕ) := addAt (pool (i+1) u) i v

@[simp] theorem pair_low (i v u : ℕ) : pair i v u i = v := by
  simp [pair, pool, addAt]

@[simp] theorem pair_high (i v u : ℕ) : pair i v u (i+1) = u := by
  simp [pair, pool, addAt]

theorem pair_empty {k : ℕ} (hk : k < i) (v u : ℕ) : pair i v u k = 0 := by
  simp [pair, pool, addAt, hk.ne', show i+1 ≠ k by omega]

theorem pair_raise (i v u : ℕ) : bump (pair i v u) (i+1) = pair i v (u+1) := by
  funext k
  simp only [bump, pair, pool, addAt, Pi.zero_apply]
  split_ifs <;> omega

theorem pair_fill (i v u : ℕ) : bump (pair i v u) i = pair i (v+1) u :=
  bump_addAt _ _ _

omit [DecidableEq Q] in
theorem pair_full (ht : ∀ z, p z ≤ i+1) :
    pair i (size p i) (size p (i+1)) = upper p i := by
  rw [pair, pool_top ht, upper_succ]

theorem Link.initial (D : Link M p i) (hr : p D.r = 1) (hi : 1 ≤ i) :
    Start M p D.t (bump (pair i 1 0) 1) 1 := by
  have ht : D.t ∈ ({D.t} : Finset Q) := mem_singleton_self _
  have hs : D.s ∉ ({D.t} : Finset Q) := by
    intro he
    have hc := congrArg p (mem_singleton.mp he)
    rw [D.ps, D.pt] at hc
    omega
  have hnr : D.r ∉ ({D.t} : Finset Q) := by
    intro he
    have hc := congrArg p (mem_singleton.mp he)
    rw [hr, D.pt] at hc
    omega
  refine ⟨[D.a], le_rfl, ?_⟩
  funext k
  have he := D.law {D.t} k
  simp only [mark, ht, hs, hnr, ite_true, ite_false, zero_mul, one_mul, unit, count_single,
    D.pt, bump, pair, pool, addAt, Pi.zero_apply] at he ⊢
  split_ifs at he ⊢ <;> omega

theorem Link.feed (D : Link M p i) (hr : p D.r = 1)
    (H : Tower M p (i+1)) (hi : 1 < i) (ht : 0 < c (i+1)) (hs : 0 < c i)
    (space : c 1 < size p 1) :
    Run M p c (bump c 1) (size p (i+1) - c (i+1) + (size p i - c i) + c 1 + 1) := by
  intro S hc
  obtain ⟨u, hu, hu', ht⟩ := H.mobile.inside le_rfl D.pt
    (show 0 < count p S (i+1) by rw [hc]; exact ht)
  have cu := (count_local hu' S).trans hc
  obtain ⟨v, hv, hv', hs⟩ := H.mobile.inside (Nat.le_succ i) D.ps
    (show 0 < count p (back M u S) i by rw [cu]; exact hs)
  have cv := (count_local hv' _).trans cu
  have ht' := (mem_local hv' (by omega) (x := D.t) (by rw [D.pt]; omega)).mpr ht
  obtain ⟨w, hw, hw', hnr⟩ := H.mobile.outside (by omega) hr
    (show count p (back M v (back M u S)) 1 < size p 1 by rw [cv]; exact space)
  have hs' := (mem_local hw' (by omega) (x := D.s) (by rw [D.ps]; omega)).mpr hs
  have ht'' := (mem_local hw' (by omega) (x := D.t) (by rw [D.pt]; omega)).mpr ht'
  refine ⟨[D.a] ++ w ++ v ++ u, ?_, ?_⟩
  · rw [hc] at hu
    rw [cu] at hv
    rw [cv] at hw
    simp only [List.length_append, List.length_singleton]; omega
  · simp only [back_append]
    rw [D.law.feeds hs' ht'' hnr, count_local hw', cv]

theorem Link.supply (D : Link M p i) (hr : p D.r = 1) (H : Tower M p (i+1))
    (hi : 1 < i) : Supply M p i := by
  intro c full hs
  have hf := full i le_rfl
  have hg := full (i+1) (Nat.le_succ i)
  have hp := H.nonempty hi.le (Nat.lt_succ_self i)
  have hq : 0 < size p (i+1) := card_pos.mpr ⟨D.t, mem_filter.mpr ⟨mem_univ _, D.pt⟩⟩
  exact (D.feed hr H hi (c := c) (by omega) (by omega) hs).mono (by omega)

/-- Raise the borrowed layer-1 vertex to P, then send 1 of the 2 vertices in P to the top layer. -/
theorem Link.promote_two (D : Link M p i) (H : Tower M p (i+1))
    (hi : 1 < i) (ht : 2 ≤ size p i) {u : ℕ} (hu : u < size p (i+1)) :
    Run M p (bump (pair i 1 u) 1) (pair i 1 (u+1)) (below p i + size p i + u) := by
  have first := H.lift (c := pair i 1 u) hi.le (Nat.le_succ i)
    (fun k _ h => pair_empty h _ _) (by rw [pair_low]; omega)
  have second := D.slide (c := pair i 1 u) H hi.le (Nat.lt_succ_self i)
    (by simpa using hu) (extra := 0) (.inr (.inl (pair_empty hi _ _)))
  rw [← pair_raise]
  exact (first.trans second).mono (by simp only [pair_low, pair_high]; omega)

/-- If P is a singleton, hold the incoming vertex from below in the layer immediately preceding it. -/
theorem Link.promote_one {k : ℕ} (L : Link M p (k+1)) (H : Tower M p (k+1+1))
    (hk : 1 ≤ k) (hp : size p (k+1) = 1) {u extra : ℕ}
    (hu : u < size p (k+1+1))
    (ok : L.t = L.r ∨ 1 < k ∨ (2 ≤ size p 1 ∧ extra = 1)) :
    Run M p (bump (pair (k+1) 1 u) 1) (pair (k+1) 1 (u+1))
      (below p (k+1) + size p (k+1) + u + extra) := by
  let c := pool (k+1+1) u
  have hz : c 1 = 0 := by simp [c, pool, addAt]
  have ht : c (k+1+1) = u := by simp [c, pool, addAt]
  have hn := H.nonempty hk (by omega)
  have first := H.lift (c := pair (k+1) 1 u) hk (by omega)
    (fun j _ hj => pair_empty (by omega) _ _) (by rw [pair_empty (by omega)]; exact hn)
  have middle := L.slide (c := bump c k) H (by omega) (by omega)
    (by simpa [bump, addAt, ht, show k ≠ k+1+1 by omega] using hu) (extra := extra) (by
      rcases ok with e | e | ⟨e, e'⟩
      · exact .inl e
      · exact .inr (.inl (by simp [bump, addAt, e.ne', hz]))
      · right; right
        simp only [bump, addAt, hz]
        split_ifs <;> omega)
  obtain ⟨F⟩ := H.links k hk (by omega)
  have last := F.slide (c := pool (k+1+1) (u+1)) H hk (by omega)
    (by simp [pool, addAt, hp]) (extra := 0) (.inr (.inl (by simp [pool, addAt])))
  change Run M p _ (bump (bump c (k+1)) k) _ at first
  rw [bump_comm c (k+1) k] at first
  have eq : bump (bump c k) (k+1+1) = bump (pool (k+1+1) (u+1)) k := by
    rw [bump_comm, show bump c (k+1+1) = pool (k+1+1) (u+1) from bump_addAt _ _ _]
  rw [eq] at middle
  refine ((first.trans middle).trans last).mono ?_
  have step := below_succ p k
  simp [bump, pair, addAt, c, pool, show k+1+1 ≠ k by omega, show k ≠ k+1+1 by omega]
  omega

/-- When both the layer below and the bottom layer are singletons, a pure swap eliminates the extra cost. -/
def Passage (M : DFA α Q) (p : Q → ℕ) (i : ℕ) : Prop :=
  i ≠ 2 ∨ size p i ≠ 1 ∨ 2 ≤ size p 1 ∨ ∃ L : Link M p i, L.t = L.r

def Promote (M : DFA α Q) (p : Q → ℕ) (i extra : ℕ) : Prop :=
  ∀ u, u < size p (i+1) →
    Run M p (bump (pair i 1 u) 1) (pair i 1 (u+1))
      (below p i + size p i + u + extra)

theorem Link.promoter (D : Link M p i) (H : Tower M p (i+1)) (hi : 1 < i)
    (pass : Passage M p i) :
    ∃ extra, (extra = 0 ∨ (extra = 1 ∧ 2 ≤ below p i)) ∧ Promote M p i extra := by
  have hn := H.nonempty hi.le (Nat.lt_succ_self i)
  by_cases he : size p i = 1
  · obtain _ | k := i
    · omega
    by_cases hk : 1 < k
    · exact ⟨0, .inl rfl, fun _ hu => D.promote_one H (by omega) he hu (.inr (.inl hk))⟩
    have eq : k = 1 := by omega
    subst k
    rcases pass with bad | bad | h2 | ⟨L, hL⟩
    · exact (bad rfl).elim
    · exact (bad he).elim
    · have hb : 2 ≤ below p (1+1) := by rw [below_succ]; omega
      exact ⟨1, .inr ⟨rfl, hb⟩, fun _ hu => D.promote_one H le_rfl he hu (.inr (.inr ⟨h2,rfl⟩))⟩
    · exact ⟨0, .inl rfl, fun _ hu => L.promote_one H le_rfl he hu (.inl hL)⟩
  exact ⟨0, .inl rfl, fun _ hu => D.promote_two H hi (by omega) hu⟩

theorem Link.grow_top (D : Link M p i) (hr : p D.r = 1)
    (H : Tower M p (i+1)) (hi : 1 < i) {extra : ℕ} (pro : Promote M p i extra)
    (u : ℕ) (hu : 1 ≤ u) (hk : u < size p (i+1)) :
    Run M p (pair i 1 u) (pair i 1 (u+1)) (Fintype.card Q + size p i + extra) := by
  have hp := H.nonempty hi.le (Nat.lt_succ_self i)
  have h1 := H.nonempty (i := 1) le_rfl (by omega)
  have r := D.feed hr H hi (c := pair i 1 u) (by simpa) (by simp) (by rw [pair_empty hi]; exact h1)
  have hn := below_top H.top
  rw [below_succ p i] at hn
  exact (r.trans (pro u hk)).mono (by rw [pair_empty hi, pair_high, pair_low]; omega)

theorem Link.grow_lower (D : Link M p i) (hr : p D.r = 1)
    (H : Tower M p (i+1)) (hi : 1 < i) (v : ℕ) (hv : 1 ≤ v) (ht : v < size p i) :
    Run M p (pair i v (size p (i+1))) (pair i (v+1) (size p (i+1)))
      (below p i + size p i + 1) := by
  have hk : 0 < size p (i+1) := card_pos.mpr ⟨D.t, mem_filter.mpr ⟨mem_univ _, D.pt⟩⟩
  have h1 := H.nonempty (i := 1) le_rfl (by omega)
  have r := D.feed hr H hi (c := pair i v (size p (i+1))) (by rw [pair_high]; exact hk)
    (by rw [pair_low]; exact hv) (by rw [pair_empty hi]; exact h1)
  have s := H.lift (c := pair i v (size p (i+1))) hi.le (Nat.le_succ i)
    (fun j _ hj => pair_empty hj _ _) (by rw [pair_low]; exact ht)
  rw [← pair_fill]
  exact (r.trans s).mono (by rw [pair_empty hi, pair_high, pair_low]; omega)

theorem quadratic_delayed {n R T K extra b : ℕ}
    (hn : R+T+K = n) (hr : 1 ≤ R) (ht : 1 ≤ T) (hk : 1 ≤ K)
    (he : extra = 0 ∨ (extra = 1 ∧ 2 ≤ R)) (hb : 2*b ≤ R*(R+1)) :
    1 + (R+T+0+extra) + (K-1)*(n+T+extra) + (T-1)*(R+T+1) + b ≤ (n-1)^2 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hk
  rw [show T-1 = u by omega, show K-1 = v by omega, show n-1 = R+u+v+1 by omega]
  subst n T K
  rcases he with h | ⟨h, hr'⟩
  · subst extra
    nlinarith
  · subst extra
    nlinarith

/-- Delayed case with double-vertex height at least 3; the singleton exception uses the passage condition. -/
theorem Link.short_reset (D : Link M p i) (hr : p D.r = 1) (H : Tower M p (i+1))
    (hi : 1 < i) (pass : Passage M p i) : Bound M ((Fintype.card Q - 1)^2) := by
  have hk : 1 ≤ size p (i+1) := card_pos.mpr ⟨D.t, mem_filter.mpr ⟨mem_univ _, D.pt⟩⟩
  have ht : 1 ≤ size p i := H.nonempty hi.le (Nat.lt_succ_self i)
  have ha : 1 ≤ below p i := card_pos.mpr ⟨D.r, mem_filter.mpr ⟨mem_univ _, hr ▸ hi⟩⟩
  have hn := below_top H.top
  rw [below_succ p i] at hn
  obtain ⟨e, he, pro⟩ := D.promoter H hi pass
  have first := (D.initial hr hi.le).trans (pro 0 hk)
  have upperSteps := repeat_steps (pair i 1) _ hk (D.grow_top hr H hi pro)
  have lowerSteps := repeat_steps (fun v => pair i v (size p (i+1))) _ ht (D.grow_lower hr H hi)
  have r := (first.trans upperSteps).trans lowerSteps
  rw [pair_full H.top] at r
  obtain ⟨b, last, hb⟩ := fill_below H (D.supply hr H hi) (Nat.le_succ i) hi.le le_rfl
  exact ((r.trans last).mono (quadratic_delayed hn ha ht hk he hb)).finish

/-! ## Standard Count Increase Across Two Layers -/

theorem Tower.card_two (H : Tower M p 2) (S : Finset Q) :
    count p S 1 + count p S 2 = S.card := by
  have e : S.filter (fun z => p z = 2) = S.filter (fun z => ¬p z = 1) := by
    ext z
    have hz := H.pos z
    have ht := H.top z
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  unfold count
  rw [e]
  exact card_filter_add_card_filter_not _

theorem Link.gain_two (D : Link M p 1) (hr : p D.r = 1) (H : Tower M p 2)
    (ht : 0 < count p S 2) (hs : count p S 1 < size p 1) :
    ∃ w : List α, w.length ≤ size p 2 - count p S 2 + count p S 1 + 1 ∧
      (back M w S).card = S.card+1 := by
  obtain ⟨u, hu, hu', ht⟩ := H.mobile.inside (i := 2) le_rfl D.pt ht
  have cu := count_local hu' S
  obtain ⟨v, hv, hv', hn⟩ := H.mobile.outside (by decide) hr
    (show count p (back M u S) 1 < size p 1 by rw [cu]; exact hs)
  have ht' := (mem_local hv' (by decide) (x := D.t) (by rw [D.pt]; decide)).mpr ht
  let V := back M v (back M u S)
  have cv : count p V = count p S := (count_local hv' _).trans cu
  refine ⟨[D.a] ++ v ++ u, ?_, ?_⟩
  · rw [cu] at hv
    simp only [List.length_append, List.length_singleton]; omega
  · simp only [back_append]
    have he1 := D.law V 1
    have he2 := D.law V 2
    have htV : D.t ∈ V := ht'
    have hnV : D.r ∉ V := hn
    simp [mark, unit, htV, hnV, cv] at he1 he2
    rw [← H.card_two, ← H.card_two S]
    change count p (back M [D.a] V) 1 + count p (back M [D.a] V) 2 = _
    omega

theorem Link.extend_two (D P : Link M p 1) (hr : p D.r = 1) (hp : P.t = P.r)
    (H : Tower M p 2) (hs : 0 < S.card) (hu : S.card < Fintype.card Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q ∧ (back M w S).card = S.card+1 := by
  have h1 := count_le p S 1
  have h2 := count_le p S 2
  have hn : size p 1 + size p 2 = Fintype.card Q := H.card_two univ
  have he := H.card_two S
  by_cases ok : 0 < count p S 2 ∧ count p S 1 < size p 1
  · obtain ⟨w, hw, hc⟩ := D.gain_two hr H ok.1 ok.2
    exact ⟨w, by omega, hc⟩
  have hn1 := H.nonempty (i := 1) le_rfl (by decide)
  have hn2 : 0 < size p 2 := card_pos.mpr ⟨P.t, mem_filter.mpr ⟨mem_univ _, P.pt⟩⟩
  let c := fun j => count p S j - unit 1 j
  have hc : count p S = bump c 1 := by
    funext j
    by_cases eq : 1 = j
    · subst j; simp [c, unit, bump, addAt]; omega
    simp [c, unit, bump, addAt, eq]
  have hl : c 1 + 1 = count p S 1 := by simp [c, unit]; omega
  have hh : c 2 = count p S 2 := by simp [c, unit]
  obtain ⟨v, hv, cv⟩ := P.slide (c := c) H le_rfl (by decide)
    (show c 2 < size p 2 by omega) (extra := 0) (.inl hp) S hc
  have vl : count p (back M v S) 1 = c 1 := by simp [cv, bump, addAt]
  have vh : count p (back M v S) 2 = c 2 + 1 := by simp [cv, bump, addAt]
  obtain ⟨w, hw, cw⟩ := D.gain_two hr H (S := back M v S) (by omega) (by omega)
  refine ⟨w ++ v, ?_, ?_⟩
  · change v.length ≤ c 2 + (size p 1 - (c 1+1)) + 0 + 1 at hv
    rw [List.length_append]; omega
  · rw [back_append, cw, ← H.card_two (back M v S)]
    omega

theorem Link.short_reset_two (D P : Link M p 1) (hr : p D.r = 1) (hp : P.t = P.r)
    (H : Tower M p 2) : Bound M ((Fintype.card Q - 1)^2) := by
  obtain ⟨u, hu, hc⟩ := D.initial hr le_rfl
  have hc' : (back M u {D.t}).card = 2 := by
    rw [← H.card_two, hc]; simp [bump, pair, pool, addAt]
  have hn : 2 ≤ Fintype.card Q := hc' ▸ card_le_univ (back M u {D.t})
  have grow (k : ℕ) (h : k+2 ≤ Fintype.card Q) :
      ∃ w : List α, w.length ≤ 1+k*Fintype.card Q ∧ (back M w {D.t}).card = k+2 := by
    induction k with
    | zero => exact ⟨u, by simpa using hu, hc'⟩
    | succ k ih =>
      obtain ⟨w, hw, hc⟩ := ih (by omega)
      obtain ⟨v, hv, he⟩ := D.extend_two P hr hp H (S := back M w {D.t}) (by omega) (by omega)
      exact ⟨v ++ w, by rw [List.length_append, Nat.succ_mul]; omega,
        by rw [back_append, he]; omega⟩
  obtain ⟨w, hw, hc⟩ := grow (Fintype.card Q-2) (by omega)
  have hf : back M w {D.t} = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  refine ⟨D.t, w, ?_, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hn
    rw [show Fintype.card Q-2 = z by omega] at hw
    rw [show Fintype.card Q-1 = z+1 by omega]
    nlinarith
  · have hx : x ∈ back M w {D.t} := by rw [hf]; simp
    simpa using hx

/-! ## Constructing a Tower from Strong Connectivity and Residuals -/

/-- Zero residual is allowed via s = r. -/
def UnitResidual (M : DFA α Q) (p : Q → ℕ) : Prop :=
  ∀ a, ∃ s r, Move p (transition M a) s r

/-- For the original weight, permutation letters fixing the outside of a layer act transitively on that layer. -/
def Independent (M : DFA α Q) (p : Q → ℕ) : Prop :=
  ∀ x y, p x = p y →
    ∃ w, (∀ a ∈ w, Function.Injective (transition M a) ∧
      (∀ z, p (M.step z a) = p z) ∧ ∀ z, p z ≠ p x → M.step z a = z) ∧ M.evalFrom x w = y

/-- No double vertex exists above height h. -/
def NoHigher (M : DFA α Q) (p : Q → ℕ) (h : ℕ) : Prop :=
  ∀ a x y, x ≠ y → M.step x a = M.step y a → p (M.step x a) ≤ h

/-- There is a permutation letter moving down from layer i+1 to layer i. -/
def Pure (M : DFA α Q) (p : Q → ℕ) (i : ℕ) : Prop :=
  ∃ a x, Function.Injective (transition M a) ∧ i < p x ∧ p (M.step x a) ≤ i

omit [Fintype Q] [DecidableEq Q] in
theorem crossing (sc : Connected M) (hx : i < p x) (hy : p y ≤ i) :
    ∃ (a : α) (z : Q), i < p z ∧ p (M.step z a) ≤ i := by
  obtain ⟨w, hw⟩ := sc x y
  obtain ⟨z, a, h1, -, h2⟩ := exit_letter (M := M) (w := w)
    (A := fun _ => True) (U := fun q => i < p q)
    (fun _ _ => trivial) hx (by rw [hw]; omega)
  exact ⟨a, z, h1, Nat.le_of_not_gt h2⟩

theorem drop (hm : Move p (transition M a) s r) (hx : i < p x) (hy : p (M.step x a) ≤ i) :
    M.step x a = s ∧ s ≠ r ∧ p s = i ∧ p x = i+1 := by
  have le : p x ≤ incoming p (transition M a) (M.step x a) :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_fiber.mpr rfl)
  have ht := hm (M.step x a)
  have he : M.step x a = s := by
    by_contra ne
    simp only [ne, ite_false] at ht
    omega
  have hr : s ≠ r := by
    intro hn
    simp [he, hn] at ht
    rw [he, hn] at le hy
    omega
  simp [he, hr] at ht
  rw [he] at le hy
  exact ⟨he, hr, by omega, by omega⟩

theorem drop_merge (hm : Move p (transition M a) s r) (hp : ∀ z, 0 < p z)
    (hx : i < p x) (hy : p (M.step x a) ≤ i)
    {u v : Q} (hne : u ≠ v) (he : transition M a u = transition M a v) :
    p (M.step u a) = i+1 := by
  obtain ⟨eq, _, hs, _⟩ := drop hm hx hy
  obtain ⟨_, _, _, h⟩ := law_merge hm hp hne he
  rcases h with h | h
  · obtain ⟨_, _, hf, hw⟩ := hm.merge hp hne he
    have hx' : x ∈ fiber (transition M a) (transition M a u) := mem_fiber.mpr (eq.trans h.symm)
    simp [hf] at hx'
    have hpos := hp s
    rcases hx' with rfl | rfl <;> omega
  · rwa [hs] at h

theorem drop_link (unit : UnitResidual M p) (hp : ∀ z, 0 < p z)
    (hx : i < p x) (hy : p (M.step x a) ≤ i) :
    ∃ L : Link M p i, Function.Injective (transition M a) → L.t = L.r := by
  obtain ⟨s, r, hm⟩ := unit a
  obtain ⟨_, ne, hs, _⟩ := drop hm hx hy
  by_cases h : Function.Injective (transition M a)
  · have pr := (hm.perm ne h).trans (congrArg (· + 1) hs)
    exact ⟨⟨a, s, r, r, hs, pr, .inl rfl, hs ▸ law_perm hm ne h⟩, fun _ => rfl⟩
  · obtain ⟨u, v, he, hne⟩ := Function.not_injective_iff.mp h
    obtain ⟨hl, hr, -, -⟩ := law_merge hm hp hne he
    exact ⟨⟨a, s, transition M a u, r, hs, drop_merge hm hp hx hy hne he,
      .inr ⟨hr, ne⟩, hs ▸ hl⟩, fun hi => (h hi).elim⟩

theorem UnitResidual.cap (H : UnitResidual M p) (hp : ∀ x, 0 < p x) (hh : 0 < h) :
    UnitResidual M (CernyMass.cap h p) := by
  intro a
  obtain ⟨s, r, hm⟩ := H a
  by_cases hs : p s < h
  · exact ⟨s, r, hm.cap_high hs⟩
  by_cases hi : Function.Injective (transition M a)
  · exact ⟨r, r, fun z => congrArg (· + _) (hm.cap_perm hi (Nat.le_of_not_lt hs) z)⟩
  obtain ⟨u, v, he, hne⟩ := Function.not_injective_iff.mp hi
  exact ⟨_, _, hm.cap_merge hp hne he hh (Nat.le_of_not_lt hs)⟩

/-- Path available when moving exclusively within upper layers. -/
def Route (M : DFA α Q) (p : Q → ℕ) (h : ℕ) (x y : Q) : Prop :=
  ∃ w, (∀ a ∈ w, Local M (cap h p) h h a) ∧ M.evalFrom x w = y

omit [Fintype Q] [DecidableEq Q] in
theorem Route.trans {z : Q} (u : Route M p h x y) (v : Route M p h y z) :
    Route M p h x z := by
  obtain ⟨w, hw, he⟩ := u
  obtain ⟨t, ht, hf⟩ := v
  refine ⟨w ++ t, fun a ha => ?_, by rw [DFA.evalFrom_of_append, he, hf]⟩
  exact (List.mem_append.mp ha).elim (hw a) (ht a)

omit [Fintype Q] [DecidableEq Q] in
theorem Independent.route (H : Independent M p) (he : p x = p y) (h : ℕ) :
    Route M p h x y := by
  obtain ⟨w, hw, hxy⟩ := H x y he
  refine ⟨w, fun a ha => ?_, hxy⟩
  obtain ⟨hi, hp, -⟩ := hw a ha
  exact ⟨hi, fun z => by simp [CernyMass.cap, hp], fun hlt => (lt_irrefl _ hlt).elim⟩

theorem upper_step (unit : UnitResidual M p) (hp : ∀ x, 0 < p x)
    (bound : NoHigher M p h) (hi : h ≤ i) (hx : i < p x) (hy : p (M.step x a) ≤ i) :
    p x = i+1 ∧ p (M.step x a) = i ∧ (∃ z, p z = i ∧ p (M.step z a) = i+1) ∧
      Local M (cap h p) h h a := by
  obtain ⟨s, r, hm⟩ := unit a
  obtain ⟨eq, hsr, hs, px⟩ := drop hm hx hy
  have inj : Function.Injective (transition M a) := by
    intro u v he
    by_contra hne
    have ht := drop_merge hm hp hx hy hne he
    have htop := bound a u v hne he
    omega
  have hf (z : Q) : fiber (transition M a) (transition M a z) = {z} := by
    ext; simp [inj.eq_iff]
  refine ⟨px, eq ▸ hs, ?_, inj, fun z => ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
  · obtain ⟨z, hz⟩ := Finite.injective_iff_surjective.mp inj r
    have pr := hm.perm hsr inj
    have he := hm r
    have hf' : fiber (transition M a) r = {z} := hz ▸ hf z
    simp [incoming, hf', Ne.symm hsr] at he
    exact ⟨z, by omega, (congrArg p hz).trans (show p r = i+1 by omega)⟩
  · have he := hm.cap_perm inj (hi.trans hs.ge) (transition M a z)
    rw [incoming, hf, sum_singleton] at he
    exact he.symm

/-- On the union of all upper layers, one can move using permutations preserving the truncated weight. -/
theorem upper_route (sc : Connected M) (unit : UnitResidual M p) (hp : ∀ x, 0 < p x)
    (ind : Independent M p) (bound : NoHigher M p h)
    (hy : p y = h) (hx : h ≤ p x) : Route M p h x y ∧ Route M p h y x := by
  suffices ∀ n, h ≤ n → ∀ z, p z = n → Route M p h z y ∧ Route M p h y z from
    this (p x) hx x rfl
  intro n
  induction n with
  | zero =>
    intro hn z hz
    have e : p z = p y := by omega
    exact ⟨ind.route e h, ind.route e.symm h⟩
  | succ i ih =>
    intro hn z hz
    by_cases he : h = i+1
    · have e : p z = p y := by omega
      exact ⟨ind.route e h, ind.route e.symm h⟩
    have hi : h ≤ i := by omega
    obtain ⟨a, u, hu, ha⟩ := crossing (p := p) (i := i) (x := z) (y := y) sc (by omega) (by omega)
    obtain ⟨pu, pa, ⟨v, pv, pb⟩, loc⟩ := upper_step unit hp bound hi hu ha
    have hop (q : Q) : Route M p h q (M.step q a) :=
      ⟨[a], fun b hb => by rwa [List.mem_singleton.mp hb], rfl⟩
    exact ⟨((ind.route (hz.trans pu.symm) h).trans (hop u)).trans (ih hi _ pa).1,
      ((ih hi _ pv).2.trans (hop v)).trans (ind.route (pb.trans hz.symm) h)⟩

theorem cap_mobile (sc : Connected M) (unit : UnitResidual M p) (hp : ∀ x, 0 < p x)
    (ind : Independent M p) (bound : NoHigher M p h) (anchor : p x = h) :
    Mobile M (cap h p) h := by
  intro i hi u v hu hv
  unfold cap at hu hv
  by_cases he : i = h
  · subst i
    rw [show min h (p u) = h by omega]
    exact (upper_route sc unit hp ind bound (x := u) anchor (by omega)).1.trans
      (upper_route sc unit hp ind bound (x := v) anchor (by omega)).2
  obtain ⟨w, hw, eq⟩ := ind u v (by omega)
  refine ⟨w, fun a ha => ?_, eq⟩
  obtain ⟨hinj, hkeep, hfix⟩ := hw a ha
  exact ⟨hinj, fun z => by simp [cap, hkeep], fun _ z hz =>
    hfix z (by unfold cap at hz; omega)⟩

/-- Merge all layers above the highest double vertex and extract moves from every downward boundary. -/
theorem cap_tower (sc : Connected M) (unit : UnitResidual M p) (hp : ∀ x, 0 < p x)
    (ind : Independent M p) (bound : NoHigher M p h) (anchor : p x = h) (base : p y = 1) :
    Tower M (cap h p) h := by
  have hh : 0 < h := anchor ▸ hp x
  have hpos : ∀ z, 0 < cap h p z := fun z => lt_min hh (hp z)
  refine ⟨hpos, fun z => min_le_left _ _, cap_mobile sc unit hp ind bound anchor, ?_⟩
  intro i hi hl
  obtain ⟨a, z, hz, he⟩ := crossing (p := cap h p) (i := i) (x := x) (y := y)
    sc (by simp [cap, anchor, hl]) (by simp [cap, base, hi, min_le_iff])
  obtain ⟨L, -⟩ := drop_link (unit.cap hp hh) hpos hz he
  exact ⟨L⟩

/-! ## Singleton Layer Exception -/

omit [Fintype Q] [DecidableEq Q] in
/-- A single word maps all states to the same vertex. -/
def Synchronizing (M : DFA α Q) : Prop :=
  ∃ (q : Q) (w : List α), ∀ z, M.evalFrom z w = q

omit [DecidableEq Q] in
theorem same_level (hi : size p i = 1) (hx : p x = i) (hy : p y = i) : x = y := by
  obtain ⟨z, hz⟩ := card_eq_one.mp hi
  have h1 : x ∈ univ.filter (fun q => p q = i) := mem_filter.mpr ⟨mem_univ _, hx⟩
  have h2 : y ∈ univ.filter (fun q => p q = i) := mem_filter.mpr ⟨mem_univ _, hy⟩
  rw [hz] at h1 h2
  exact (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm

/-- At height 3 with singleton bottom two layers, pairs containing an upper vertex stay separated under this condition. -/
theorem pair_invariant (H : Tower M p 3) (unit : UnitResidual M p)
    (hone : size p 1 = 1) (htwo : size p 2 = 1) (nd : ¬ Nonempty (Direct M p 3))
    (np : ¬ Pure M p 2) (a : α) (hxy : x ≠ y) (hx : p x = 3) :
    M.step x a ≠ M.step y a ∧ (p (M.step x a) = 3 ∨ p (M.step y a) = 3) := by
  obtain ⟨s, r, hm⟩ := unit a
  have ne : M.step x a ≠ M.step y a := by
    intro eq
    obtain ⟨_, _, _, hw⟩ := hm.merge H.pos hxy eq
    have hs : p s = 3 := by omega
    obtain ⟨hl, hr, -, ht⟩ := law_merge hm H.pos hxy eq
    have ht' : transition M a x = s := ht.resolve_right (by
      have := H.top (transition M a x); omega)
    rw [ht', hs] at hl
    exact nd ⟨⟨a, s, r, hs, hr, hl⟩⟩
  refine ⟨ne, ?_⟩
  by_contra! bad
  have hfx := H.top (M.step x a)
  have hfy := H.top (M.step y a)
  have hpy := H.pos (M.step y a)
  obtain ⟨es, _, ps, _⟩ := drop (i := 2) (x := x) hm (by omega) (by omega)
  have px : p (M.step x a) = 2 := es ▸ ps
  have py : p (M.step y a) = 1 := by
    by_contra h
    exact ne (same_level htwo px (by omega))
  have hn : ¬ Function.Injective (transition M a) :=
    fun inj => np ⟨a, x, inj, by omega, by omega⟩
  obtain ⟨u, v, he, hne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨pr, hf, _, _⟩ := hm.merge H.pos hne he
  have hy : y ∈ fiber (transition M a) r := mem_fiber.mpr (same_level hone py pr)
  rw [hf] at hy
  simp at hy

theorem passage_of_sync (H : Tower M p (i+1)) (unit : UnitResidual M p)
    (nd : ¬ Nonempty (Direct M p (i+1))) (sync : i+1 = 3 → 2 ≤ size p 1 ∨ Synchronizing M)
    (anchor : p x = i+1) : Passage M p i := by
  by_cases hi : i = 2
  · subst i
    by_cases ht : size p 2 = 1
    · by_cases hl : 2 ≤ size p 1
      · exact .inr (.inr (.inl hl))
      have h1 := H.nonempty (i := 1) le_rfl (by decide)
      have hone : size p 1 = 1 := by omega
      by_cases pure : Pure M p 2
      · obtain ⟨a, z, inj, h1, h2⟩ := pure
        obtain ⟨L, hL⟩ := drop_link unit H.pos h1 h2
        exact .inr (.inr (.inr ⟨L, hL inj⟩))
      obtain ⟨q, w, hw⟩ := (sync rfl).resolve_left hl
      have keep (v : List α) (z u : Q) (hne : z ≠ u) (hz : p z = 3) :
          M.evalFrom z v ≠ M.evalFrom u v := by
        induction v generalizing z u with
        | nil => exact hne
        | cons a v ih =>
          obtain ⟨ne, h | h⟩ := pair_invariant H unit hone ht nd pure a hne hz
          · exact ih _ _ ne h
          · exact (ih _ _ ne.symm h).symm
      obtain ⟨L⟩ := H.links 2 (by decide) (by decide)
      have hne : x ≠ L.s := fun eq => by
        have := congrArg p eq
        rw [anchor, L.ps] at this
        contradiction
      exact (keep w x L.s hne anchor ((hw x).trans (hw L.s).symm)).elim
    exact .inr (.inl ht)
  exact .inl hi

/-- Upper bound from the original weight and highest double vertex; synchronizability is used only at height 3. -/
theorem short_reset (sc : Connected M) (hp : ∀ z, 0 < p z)
    (unit : UnitResidual M p) (ind : Independent M p) (bound : NoHigher M p h)
    (hne : x ≠ y) (he : M.step x a = M.step y a) (ht : p (M.step x a) = h)
    (hh : 2 ≤ h)
    (kind : 3 ≤ h ∨ Pure M p 1 ∨ ∃ r, Move p (transition M a) (M.step x a) r)
    (sync : h = 3 → 2 ≤ size p 1 ∨ Synchronizing M) : Bound M ((Fintype.card Q - 1)^2) := by
  obtain ⟨_, r₀, hm₀⟩ := unit a
  have hr₀ := (hm₀.merge hp hne he).1
  have H := cap_tower sc unit hp ind bound ht hr₀
  have uc := unit.cap hp (h := h) (by omega)
  have ht' : cap h p (transition M a x) = h := by simp [cap, transition, ht]
  by_cases direct : Nonempty (Direct M (cap h p) h)
  · obtain ⟨D⟩ := direct
    exact D.short_reset H hh
  have other : 3 ≤ h ∨ Pure M p 1 := by
    rcases kind with h3 | pure | ⟨r, hm⟩
    · exact .inl h3
    · exact .inr pure
    have cr := hm.cap_merge hp hne he (k := h) (by omega) ht.ge
    obtain ⟨hl, hr, _, _⟩ := law_merge cr H.pos hne he
    rw [ht'] at hl
    exact (direct ⟨⟨a, transition M a x, r, ht', hr, hl⟩⟩).elim
  obtain ⟨s, r, hm⟩ := uc a
  obtain ⟨hl, hr, hsr, eq | hs⟩ := law_merge hm H.pos hne he
  · rw [eq] at ht' hl
    rw [ht'] at hl
    exact (direct ⟨⟨a, s, r, ht', hr, hl⟩⟩).elim
  let i := h-1
  have hi : h = i+1 := by unfold i; omega
  have ps : cap h p s = i := by omega
  let D : Link M (cap h p) i :=
    ⟨a, s, transition M a x, r, ps, ht'.trans hi, .inr ⟨hr, hsr⟩, ps ▸ hl⟩
  have H' : Tower M (cap h p) (i+1) := by rw [← hi]; exact H
  by_cases large : 1 < i
  · have nd : ¬ Nonempty (Direct M (cap h p) (i+1)) := by rw [← hi]; exact direct
    have same : size (cap h p) 1 = size p 1 := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro z _
      unfold cap
      omega
    have pass := passage_of_sync H' uc nd (fun h3 => by
      rw [same]; exact sync (hi.trans h3)) D.pt
    exact D.short_reset hr H' large pass
  have heq : i = 1 := by omega
  have lower : ∃ L : Link M (cap h p) i, cap h p L.r = 1 := ⟨D, hr⟩
  obtain ⟨b, u, inj, hu, hb⟩ := other.resolve_left (by omega)
  obtain ⟨P, hP⟩ := drop_link uc H.pos (x := u) (i := 1) (a := b)
    (show 1 < cap h p u by unfold cap; omega)
    (show cap h p (M.step u b) ≤ 1 by unfold cap; omega)
  rw [heq] at H' lower
  obtain ⟨L, hL⟩ := lower
  exact L.short_reset_two P hL (hP inj) H'

/-- If the maximum double-vertex weight is at least 3, a quadratic upper bound holds regardless of the number of layers. -/
theorem high_reset (sc : Connected M) (hp : ∀ z, 0 < p z)
    (unit : UnitResidual M p) (ind : Independent M p) (bound : NoHigher M p h)
    (hne : x ≠ y) (he : M.step x a = M.step y a) (ht : p (M.step x a) = h)
    (hh : 3 ≤ h) (sync : Synchronizing M) : Bound M ((Fintype.card Q - 1)^2) :=
  short_reset sc hp unit ind bound hne he ht (by omega) (.inl hh) (fun _ => .inr sync)

/-! ## Canonical Weight When Each Letter Misses at Most 1 Vertex -/

theorem unit_of_deficit (hd : ∀ a, deficit p (transition M a) ≤ 1) : UnitResidual M p := by
  intro a
  let f := transition M a
  have le (z : Q) : p z - incoming p f z ≤ deficit p f :=
    single_le_sum (f := fun y => p y - incoming p f y) (fun _ _ => Nat.zero_le _) (mem_univ z)
  have hd' : deficit p f ≤ 1 := hd a
  by_cases hz : deficit p f = 0
  · refine ⟨M.start, M.start, move_of_le (fun z => ?_)⟩
    have h := le z
    change p z + _ ≤ incoming p f z + _
    omega
  have neg : ∃ r, incoming p f r < p r := by
    by_contra! hn
    exact hz (sum_eq_zero (fun r _ => Nat.sub_eq_zero_of_le (hn r)))
  have pos : ∃ s, p s < incoming p f s := by
    by_contra! hn
    apply hz
    rw [deficit_eq_surplus]
    exact sum_eq_zero (fun s _ => Nat.sub_eq_zero_of_le (hn s))
  obtain ⟨r, hr⟩ := neg
  obtain ⟨s, hs⟩ := pos
  refine ⟨s, r, move_of_le (fun z => ?_)⟩
  change p z + _ ≤ incoming p f z + _
  by_cases h : z = s
  · subst z; simp only [ite_true]; omega
  simp only [h, ite_false, add_zero]
  by_cases e : z = r
  · subst z; simp only [ite_true]
    have h' := le r
    omega
  have hpair : ∑ x ∈ ({z,r} : Finset Q), (p x - incoming p f x) ≤ deficit p f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (notMem_singleton.mpr e), sum_singleton] at hpair
  omega

theorem unit_of_good (good : Good M p) (rank : ∀ a, holes (transition M a) ≤ 1) :
    UnitResidual M p := by
  apply unit_of_deficit
  intro a
  rw [good.minimal]
  exact rank a

/-- Under a weight achieving the minimum deficit, no permutation moves downward. -/
theorem no_pure_of_good (good : Good M p) (unit : UnitResidual M p) (hi : 1 ≤ i) :
    ¬ Pure M p i := by
  rintro ⟨a, x, inj, hx, hfx⟩
  obtain ⟨s, r, hm⟩ := unit a
  obtain ⟨-, ne, ps, -⟩ := drop hm hx hfx
  have pr := hm.perm ne inj
  have he := hm r
  have h := good.2 a r
  simp [Ne.symm ne] at he
  omega

/-- When some letter misses at least 1 vertex, the maximum-weight layer contains a double vertex. -/
theorem good_high_reset (sc : Connected M) (good : Good M p) (hole : HasHole M)
    (rank : ∀ a, holes (transition M a) ≤ 1) (ind : Independent M p)
    (high : ∃ z, 3 ≤ p z) :
    Bound M ((Fintype.card Q - 1)^2) := by
  obtain ⟨a, y, hy⟩ := hole
  have hf : fiber (transition M a) y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz => hy z (mem_fiber.mp hz)
  have py := good.2 a y
  simp [incoming, hf] at py
  obtain ⟨u, hu⟩ := high
  obtain ⟨v, -, hv⟩ := exists_max_image univ p ⟨u, mem_univ _⟩
  have top := hu.trans (hv u (mem_univ _))
  have unit := unit_of_good good rank
  obtain ⟨b, z, hz, he⟩ := crossing (i := p v - 1) (p := p) (x := v) (y := y)
    sc (by omega) (by omega)
  have hn : ¬ Function.Injective (transition M b) :=
    fun inj => no_pure_of_good good unit (i := p v - 1) (by omega) ⟨b, z, inj, hz, he⟩
  obtain ⟨x, w, eq, ne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨s, r, hm⟩ := unit b
  have ht := drop_merge hm good.1 hz he ne eq
  have bound : NoHigher M p (p v) := fun _ _ _ _ _ => hv _ (mem_univ _)
  have base : 2 ≤ size p 1 := by
    obtain ⟨d, z', hz', hd⟩ := crossing (i := 1) (p := p) (x := u) (y := y) sc (by omega) py
    have hd' : ¬ Function.Injective (transition M d) :=
      fun inj => no_pure_of_good good unit le_rfl ⟨d, z', inj, hz', hd⟩
    obtain ⟨z₁, z₂, e, n⟩ := Function.not_injective_iff.mp hd'
    obtain ⟨s', r', hm'⟩ := unit d
    obtain ⟨-, ns, ps, -⟩ := drop hm' hz' hd
    have pr := (hm'.merge good.1 n e).1
    exact one_lt_card.mpr ⟨s', mem_filter.mpr ⟨mem_univ _, ps⟩,
      r', mem_filter.mpr ⟨mem_univ _, pr⟩, ns⟩
  exact short_reset sc good.1 unit ind bound ne eq (by omega) (by omega) (.inl top)
    (fun _ => .inl base)

/-- When each letter misses at most 1 vertex, the bound is determined by the maximum canonical weight and within-layer moves. -/
theorem canonical_high_reset [Fintype α] (sc : Connected M) (hole : HasHole M)
    (rank : ∀ a, holes (transition M a) ≤ 1) (ind : Independent M (canonical M))
    (high : ∃ z, 3 ≤ canonical M z) :
    Bound M ((Fintype.card Q - 1)^2) :=
  good_high_reset sc (canonical_good M) hole rank ind high

end CernyLayers
