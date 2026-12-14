module

public import Cerny.Rectangles
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pi

/-!
# Sampling pair sequences with sparse subsequent edges

Color each point independently with m colors and sample the color-0 points. Conditioned on selecting two endpoints,
we bound collisions with subsequent edges and the variance of points falling outside the set via finite sums.
-/

@[expose] public section

namespace CernySample

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {m d t D k l : ℕ} [NeZero m]

/-- Sample consisting of points of color 0. -/
def picked (σ : Q → Fin m) := univ.filter fun z => σ z = 0

/-- Set of colorings whose sample contains all points of A. -/
def covers (m : ℕ) [NeZero m] (A : Finset Q) : Finset (Q → Fin m) :=
  univ.filter fun σ => A ⊆ picked σ

omit [DecidableEq Q] in
@[simp] theorem mem_picked {σ : Q → Fin m} {x : Q} : x ∈ picked σ ↔ σ x = 0 := by
  simp [picked]

@[simp] theorem mem_covers {σ : Q → Fin m} {A : Finset Q} :
    σ ∈ covers m A ↔ A ⊆ picked σ := by simp [covers]

theorem covers_empty (m : ℕ) [NeZero m] : covers m (∅ : Finset Q) = univ := by
  ext; simp

/-- Fixing the color of a new point to 0 divides the number of colorings by exactly m. -/
theorem card_force (m : ℕ) [NeZero m] {x : Q} {A : Finset Q} (hx : x ∉ A) :
    m * (covers m (insert x A)).card = (covers m A).card := by
  have eq : ((univ : Finset (Fin m)) ×ˢ covers m (insert x A)).card =
      m * (covers m (insert x A)).card := by simp
  rw [← eq]
  apply card_bij (fun p _ => Function.update p.2 x p.1)
  · rintro ⟨a, σ⟩ hp
    have hs := mem_covers.mp (mem_product.mp hp).2
    apply mem_covers.mpr
    intro y hy
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    simpa [Function.update_of_ne hne] using mem_picked.mp (hs (mem_insert_of_mem hy))
  · rintro ⟨a, σ⟩ hp ⟨b, τ⟩ hq e
    have hs := mem_picked.mp (mem_covers.mp (mem_product.mp hp).2 (mem_insert_self x A))
    have ht := mem_picked.mp (mem_covers.mp (mem_product.mp hq).2 (mem_insert_self x A))
    have he : a = b := by simpa using congrFun e x
    apply Prod.ext he
    funext y
    by_cases h : y = x
    · subst y; exact hs.trans ht.symm
    simpa [Function.update_of_ne h] using congrFun e y
  · intro σ hs
    refine ⟨(σ x, Function.update σ x 0), mem_product.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · apply mem_covers.mpr
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · simp
      have hne : y ≠ x := fun e => hx (e ▸ h)
      simpa [Function.update_of_ne hne] using mem_picked.mp (mem_covers.mp hs h)
    · simp

theorem card_pair_covers (m : ℕ) [NeZero m] {x y : Q} (hne : x ≠ y) :
    m^2 * (covers m {x,y}).card = Fintype.card (Q → Fin m) := by
  have h1 := card_force m (A := ∅) (x := y) (by simp)
  rw [covers_empty, card_univ] at h1
  rw [sq, mul_assoc, card_force m (notMem_singleton.mpr hne)]
  exact h1

/-- Count the sampled points lying in E. -/
def hits (E : Finset Q) (σ : Q → Fin m) := (E ∩ picked σ).card

theorem hits_eq (E : Finset Q) (σ : Q → Fin m) :
    hits E σ = ∑ x ∈ E, if x ∈ picked σ then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter]
  simp [hits]

theorem filter_picked (m : ℕ) [NeZero m] (A : Finset Q) (x : Q) :
    (covers m A).filter (fun σ => x ∈ picked σ) = covers m (insert x A) := by
  ext σ
  simp [insert_subset_iff, and_comm]

/-- Conditioned on selecting A, the expected number of sampled points in E is |E| / m. -/
theorem first_moment (m : ℕ) [NeZero m] {A E : Finset Q} (h : Disjoint E A) :
    m * ∑ σ ∈ covers m A, hits E σ = E.card * (covers m A).card := by
  simp_rw [hits_eq]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _ ∈ E, (covers m A).card := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter, filter_picked]
      simpa using card_force m (disjoint_left.mp h hx)
    _ = _ := by simp

theorem hits_erase {E : Finset Q} {x : Q} (hx : x ∈ E) {σ : Q → Fin m} (hs : x ∈ picked σ) :
    hits E σ = hits (E.erase x) σ + 1 := by
  rw [hits_eq, hits_eq]
  simpa only [ite_eq_left hs] using (sum_erase_add _ (fun y => if y ∈ picked σ then 1 else 0) hx).symm

/-- Express the square by recounting the number of sampled points from each selected point. -/
theorem hits_square (E : Finset Q) (σ : Q → Fin m) :
    (hits E σ)^2 = ∑ x ∈ E, if x ∈ picked σ then hits E σ else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, sq]
  rfl

theorem second_moment (m : ℕ) [NeZero m] {A E : Finset Q} (h : Disjoint E A) :
    m^2 * ∑ σ ∈ covers m A, (hits E σ)^2 ≤
      (m*E.card + E.card^2) * (covers m A).card := by
  simp_rw [hits_square]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _ ∈ E, (m + E.card) * (covers m A).card := by
      apply sum_le_sum
      intro x hx
      have hxA := disjoint_left.mp h hx
      have he : Disjoint (E.erase x) (insert x A) := by
        apply disjoint_left.mpr
        intro y hy hy'
        exact (mem_insert.mp hy').elim (mem_erase.mp hy).1
          (disjoint_left.mp h (mem_of_mem_erase hy))
      have count : ∑ σ ∈ covers m (insert x A), hits E σ =
          ∑ σ ∈ covers m (insert x A), (hits (E.erase x) σ + 1) :=
        sum_congr rfl (fun σ hs => hits_erase hx (mem_covers.mp hs (mem_insert_self _ _)))
      rw [← sum_filter, filter_picked, count, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      rw [sq, mul_assoc, mul_add m, first_moment m he]
      calc
        _ = ((E.erase x).card + m) * (m * (covers m (insert x A)).card) := by ring
        _ ≤ _ := by
          rw [card_force m hxA, Nat.add_comm]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (card_le_card (erase_subset _ _)) _)
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- Chebyshev's inequality for upward deviations of the count, before dividing by the sample space size. -/
theorem too_many (m : ℕ) [NeZero m] {A E : Finset Q} (h : Disjoint E A)
    (cut : E.card + t ≤ m * d) :
    t^2 * ((covers m A).filter fun σ => d < hits E σ).card ≤
      m * E.card * (covers m A).card := by
  have point (σ : Q → Fin m) :
      (if d < hits E σ then t^2 else 0) + (2 * E.card) * (m * hits E σ) ≤
        m^2 * (hits E σ)^2 + E.card^2 := by
    split
    next ht =>
      have hl := cut.trans (Nat.mul_le_mul_left m ht.le)
      nlinarith [Nat.mul_le_mul hl hl]
    next =>
      rcases le_total E.card (m * hits E σ) with h1 | h1
      · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
        rw [← mul_pow, hu]
        nlinarith
      · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
        rw [← mul_pow, hu]
        nlinarith
  have hs := sum_le_sum (s := covers m A) (fun σ _ => point σ)
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum,
    first_moment m h, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
  nlinarith only [hs, second_moment m h]

/-! ## Collisions between already chosen endpoints and subsequent edges -/

variable {x y : Fin l → Q} {Y : Fin l → Finset Q}

/-- Indices of edges appearing after e i with both endpoints in Y i. -/
def after (x y : Fin l → Q) (Y : Fin l → Finset Q) (i : Fin l) :=
  univ.filter fun j => i < j ∧ x j ∈ Y i ∧ y j ∈ Y i

def degree (x y : Fin l → Q) (J : Finset (Fin l)) (q : Q) :=
  (J.filter fun j => q ∈ ({x j, y j} : Finset Q)).card

/-- Colorings containing at least one subsequent edge. -/
def collision (m : ℕ) [NeZero m] (x y : Fin l → Q) (J : Finset (Fin l)) (i : Fin l) :=
  J.biUnion fun j => covers m ({x i, y i} ∪ {x j, y j})

omit [Fintype Q] in
theorem degree_count (x y : Fin l → Q) (J : Finset (Fin l)) (q : Q) :
    ∑ j ∈ J, (if q ∈ ({x j, y j} : Finset Q) then 1 else 0) = degree x y J q := by
  rw [← sum_filter]
  simp [degree]

omit [Fintype Q] in
theorem mem_after {i j : Fin l} :
    j ∈ after x y Y i ↔ i < j ∧ x j ∈ Y i ∧ y j ∈ Y i := by simp [after]

theorem edge_count {J : Finset (Fin l)} (bound : ∀ z, degree x y J z ≤ k) :
    J.card ≤ Fintype.card Q * k := by
  calc
    _ = ∑ j ∈ J, 1 := by simp
    _ ≤ ∑ j ∈ J, ∑ z : Q, (if z ∈ ({x j, y j} : Finset Q) then 1 else 0) := by
      apply sum_le_sum
      intro j _
      exact le_trans (by simp : 1 ≤ if x j ∈ ({x j, y j} : Finset Q) then 1 else 0)
        (single_le_sum (f := fun z => if z ∈ ({x j, y j} : Finset Q) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ (x j)))
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _ : Q, k := sum_le_sum fun z _ => (degree_count x y J z).le.trans (bound z)
        _ = _ := by simp

/-- Fix the colors of 2 points when endpoints are disjoint, and at least 1 point when they share an endpoint. -/
theorem joint (m : ℕ) [NeZero m] {a b u v : Q} (hab : a ≠ b) (huv : u ≠ v)
    (diff : ({u,v} : Finset Q) ≠ {a,b}) :
    m^2 * (covers m ({a,b} ∪ {u,v})).card ≤
      (1 + m * (if a ∈ ({u,v} : Finset Q) then 1 else 0) +
        m * (if b ∈ ({u,v} : Finset Q) then 1 else 0)) * (covers m {a,b}).card := by
  by_cases h : a ∈ ({u,v} : Finset Q) ∨ b ∈ ({u,v} : Finset Q)
  · have hn : ¬ ({u,v} : Finset Q) ⊆ {a,b} := by
      intro hs
      exact diff (eq_of_subset_of_card_le hs (by
        rw [card_pair_eq_two_iff.mpr hab, card_pair_eq_two_iff.mpr huv]))
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hn
    have sub : covers m ({a,b} ∪ {u,v}) ⊆ covers m (insert z {a,b}) := by
      intro σ hs
      exact mem_covers.mpr (Subset.trans
        (insert_subset_iff.mpr ⟨mem_union_right _ hz, subset_union_left⟩) (mem_covers.mp hs))
    calc
      _ ≤ m^2 * (covers m (insert z {a,b})).card := Nat.mul_le_mul_left _ (card_le_card sub)
      _ = m * (covers m {a,b}).card := by rw [sq, mul_assoc, card_force m hz']
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rcases h with h | h <;> rw [ite_eq_left h, mul_one] <;> omega
  · obtain ⟨ha,hb⟩ := not_or.mp h
    have hu : u ∉ insert v ({a,b} : Finset Q) := by
      simp only [mem_insert, mem_singleton] at ha hb ⊢
      grind
    have hv : v ∉ ({a,b} : Finset Q) := by
      simp only [mem_insert, mem_singleton] at ha hb ⊢
      grind
    have e : ({a,b} : Finset Q) ∪ {u,v} = insert u (insert v {a,b}) := by
      ext
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [e, sq, mul_assoc, card_force m hu, card_force m hv, ite_eq_right ha, ite_eq_right hb]
    simp

theorem collision_bound (m : ℕ) [NeZero m] (i : Fin l)
    (distinct : ∀ j, x j ≠ y j)
    (unique : Function.Injective (fun j => ({x j, y j} : Finset Q)))
    (bound : ∀ z, degree x y (after x y Y i) z ≤ k) :
    m^2 * (collision m x y (after x y Y i) i).card ≤
      ((Fintype.card Q + 2*m)*k) * (covers m {x i, y i}).card := by
  let J := after x y Y i
  calc
    _ ≤ m^2 * ∑ j ∈ J, (covers m ({x i, y i} ∪ {x j, y j})).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ j ∈ J, (1 + m * (if x i ∈ ({x j, y j} : Finset Q) then 1 else 0) +
        m * (if y i ∈ ({x j, y j} : Finset Q) then 1 else 0)) * (covers m {x i, y i}).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      exact joint m (distinct i) (distinct j) (fun he => (mem_after.mp hj).1.ne (unique he).symm)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        degree_count, degree_count, sum_const, smul_eq_mul, mul_one]
      apply Nat.mul_le_mul_right
      dsimp [J]
      nlinarith only [edge_count bound, Nat.mul_le_mul_left m (bound (x i)),
        Nat.mul_le_mul_left m (bound (y i))]

/-! ## Double-counting surviving edges and colorings -/

/-- Colorings that select both endpoints of edge i and satisfy both the complement-size and subsequent-edge conditions. -/
def good (m d : ℕ) [NeZero m] (x y : Fin l → Q) (Y : Fin l → Finset Q) (i : Fin l) :=
  (covers m {x i, y i}).filter fun σ =>
    hits (Y i)ᶜ σ ≤ d ∧ σ ∉ collision m x y (after x y Y i) i

theorem mem_good {i : Fin l} {σ : Q → Fin m} :
    σ ∈ good m d x y Y i ↔ ({x i, y i} : Finset Q) ⊆ picked σ ∧
      hits (Y i)ᶜ σ ≤ d ∧ σ ∉ collision m x y (after x y Y i) i := by
  rw [good, mem_filter, mem_covers]

theorem count_bad (m d : ℕ) [NeZero m] (x y : Fin l → Q) (Y : Fin l → Finset Q) (i : Fin l) :
    (covers m {x i, y i}).card ≤ (good m d x y Y i).card +
      ((covers m {x i, y i}).filter fun σ => d < hits (Y i)ᶜ σ).card +
      (collision m x y (after x y Y i) i).card := by
  refine le_trans ?_ (Nat.add_le_add_right (card_union_le _ _) _)
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro σ hσ
  by_cases hc : σ ∈ collision m x y (after x y Y i) i
  · exact mem_union_right _ hc
  apply mem_union_left
  rcases lt_or_ge d (hits (Y i)ᶜ σ) with h | h
  · exact mem_union_right _ (mem_filter.mpr ⟨hσ,h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hσ,h,hc⟩)

/-- Lower bound on colorings in which a given edge survives; the RHS error terms are complement excess and subsequent-edge collisions. -/
theorem per_edge (m : ℕ) [NeZero m] (i : Fin l) (distinct : ∀ j, x j ≠ y j)
    (unique : Function.Injective (fun j => ({x j, y j} : Finset Q)))
    (inside : x i ∈ Y i ∧ y i ∈ Y i) (size : (Y i)ᶜ.card ≤ D)
    (bound : ∀ z, degree x y (after x y Y i) z ≤ k) (cut : D + t ≤ m*d) :
    m^2 * t^2 * Fintype.card (Q → Fin m) ≤ m^4 * t^2 * (good m d x y Y i).card +
      (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) * Fintype.card (Q → Fin m) := by
  have hd : Disjoint (Y i)ᶜ ({x i,y i} : Finset Q) := by
    apply disjoint_left.mpr
    intro z hz hz'
    apply mem_compl.mp hz
    rcases mem_insert.mp hz' with rfl | h
    · exact inside.1
    · exact (mem_singleton.mp h).symm ▸ inside.2
  have ho := too_many m hd ((Nat.add_le_add_right size t).trans cut)
  have hc := collision_bound m i distinct unique bound
  have he := count_bad m d x y Y i
  have hs := Nat.mul_le_mul_right (covers m {x i, y i}).card size
  rw [← card_pair_covers m (distinct i)]
  nlinarith only [Nat.mul_le_mul_left (m^4 * t^2) he, Nat.mul_le_mul_left (m^4) ho,
    Nat.mul_le_mul_left (m^2 * t^2) hc, Nat.mul_le_mul_left (m^5) hs]

/-- Fix a coloring. Adding everything outside the sample to Y allows applying the earlier pair-sequence theorem. -/
theorem per_sample (d : ℕ) (σ : Q → Fin m)
    (distinct : ∀ i, x i ≠ y i) (inside : ∀ i, x i ∈ Y i ∧ y i ∈ Y i) :
    (univ.filter fun i => σ ∈ good m d x y Y i).card ≤ (d+2).choose 2 := by
  let J := univ.filter fun i => σ ∈ good m d x y Y i
  let f : Fin J.card ↪o Fin l := J.orderEmbOfFin rfl
  have hg (i : Fin J.card) : σ ∈ good m d x y Y (f i) :=
    (mem_filter.mp (show f i ∈ J from J.orderEmbOfFin_mem rfl i)).2
  let A (i : Fin J.card) := ((Y (f i))ᶜ ∩ picked σ)ᶜ
  have sub (i) : Y (f i) ⊆ A i := by
    intro z hz
    exact mem_compl.mpr fun hm => mem_compl.mp (mem_inter.mp hm).1 hz
  have back (i) {z} (hz : z ∈ picked σ) (ha : z ∈ A i) : z ∈ Y (f i) := by
    by_contra hh
    exact mem_compl.mp ha (mem_inter.mpr ⟨mem_compl.mpr hh, hz⟩)
  apply CernyRectangles.pairs (fun i => x (f i)) (fun i => y (f i)) A
    (fun i => distinct (f i)) (fun i => ⟨sub i (inside (f i)).1, sub i (inside (f i)).2⟩)
  · intro i j hij
    by_contra! h
    obtain ⟨hi, _, hn⟩ := mem_good.mp (hg i)
    have hj := (mem_good.mp (hg j)).1
    apply hn
    refine mem_biUnion.mpr ⟨f j, mem_after.mpr ⟨f.strictMono hij, ?_, ?_⟩,
      mem_covers.mpr (union_subset_iff.mpr ⟨hi,hj⟩)⟩
    · exact back i (hj (by simp)) h.1
    · exact back i (hj (by simp)) h.2
  · intro i
    simpa [A, hits] using (mem_good.mp (hg i)).2.1

theorem count_good (m d : ℕ) [NeZero m]
    (distinct : ∀ i, x i ≠ y i) (inside : ∀ i, x i ∈ Y i ∧ y i ∈ Y i) :
    ∑ i, (good m d x y Y i).card ≤ Fintype.card (Q → Fin m) * (d+2).choose 2 := by
  calc
    _ = ∑ i, ∑ σ : Q → Fin m, if σ ∈ good m d x y Y i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _ : Q → Fin m, (d+2).choose 2 := by
      rw [sum_comm]
      apply sum_le_sum
      intro σ _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact per_sample d σ distinct inside
    _ = _ := by simp

/-- Finite upper bound for pair sequences whose subsequent edges have maximum degree at most k.

Color each point with m colors and discard colorings with more than d sampled points from the complement.
When D + t ≤ m d, the error ratios from excess and collisions are at most
m D / t² and (|Q| + 2m) k / m², respectively (for t > 0). -/
theorem pairs (m : ℕ) [NeZero m] (x y : Fin l → Q) (Y : Fin l → Finset Q)
    (distinct : ∀ i, x i ≠ y i)
    (unique : Function.Injective (fun i => ({x i, y i} : Finset Q)))
    (inside : ∀ i, x i ∈ Y i ∧ y i ∈ Y i) (size : ∀ i, (Y i)ᶜ.card ≤ D)
    (bound : ∀ i z, degree x y (after x y Y i) z ≤ k) (cut : D + t ≤ m*d) :
    l * m^2 * t^2 ≤ m^4 * t^2 * (d+2).choose 2 +
      l * (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    per_edge m i distinct unique (inside i) (size i) (bound i) cut)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib, ← mul_sum,
    sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  have hc := Nat.mul_le_mul_left (m^4 * t^2) (count_good m d distinct inside)
  refine Nat.le_of_mul_le_mul_right (c := Fintype.card (Q → Fin m)) ?_ Fintype.card_pos
  nlinarith only [hs,hc]

/-- Polynomial form with d = ⌊(D + t) / m⌋ + 1, suitable for passing to the limit along sequences. -/
theorem pairs_polynomial (m t : ℕ) [NeZero m] (x y : Fin l → Q) (Y : Fin l → Finset Q)
    (distinct : ∀ i, x i ≠ y i)
    (unique : Function.Injective (fun i => ({x i, y i} : Finset Q)))
    (inside : ∀ i, x i ∈ Y i ∧ y i ∈ Y i) (size : ∀ i, (Y i)ᶜ.card ≤ D)
    (bound : ∀ i z, degree x y (after x y Y i) z ≤ k) :
    2 * l * m^2 * t^2 ≤ m^2 * t^2 * (D+t+3*m) * (D+t+2*m) +
      2 * l * (m^3 * D + t^2 * ((Fintype.card Q + 2*m)*k)) := by
  let d := (D+t) / m + 1
  have cut : D+t ≤ m*d := (Nat.lt_mul_div_succ _ (NeZero.pos m)).le
  have hs := pairs m x y Y distinct unique inside size bound cut
  have h₁ : m * (d+1) ≤ D+t+2*m := by
    dsimp [d]
    nlinarith only [Nat.mul_div_le (D+t) m]
  have h₂ : m * (d+2) ≤ D+t+3*m := by nlinarith only [h₁]
  have hc : (d+2).choose 2 * 2 = (d+2) * (d+1) := by
    simpa using Nat.choose_succ_right_eq (d+2) 1
  have hp : m^2 * (d+2).choose 2 * 2 ≤ (D+t+3*m) * (D+t+2*m) := by
    rw [mul_assoc, hc]
    nlinarith only [Nat.mul_le_mul h₂ h₁]
  nlinarith only [hs, Nat.mul_le_mul_left (m^2 * t^2) hp]

end CernySample
