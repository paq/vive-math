module

public import Cerny.SmoothCover
import Mathlib.Data.Fintype.BigOperators

/-!
# Preservation of Pair Averages

For a set A, examine the product of powers of the fractions remaining in two neighborhoods.
Arranging k samples from each turns this product into the inner product of a 2k-th moment
with a box indicator. Append image sequences to the original sequence until no large
difference remains in either direction.
-/

@[expose] public section

namespace CernyOscillation

open Finset CernyExpansion CernyLinkExtrema CernySparseCover

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {M : DFA α V} {G : V → Finset V} {r p e η ρ : ℚ} {k T : ℕ}

private def rect (U W : Finset V) (t : (Fin k → V) × (Fin k → V)) :=
  box U t.1 * box W t.2

private def mixPair (A : I → Finset V) (t : (Fin k → V) × (Fin k → V)) :=
  avg fun i => rect (A i)ᶜ (A i)ᶜ t

private theorem dot_rect (r : ℚ) (k : ℕ) (A B C D : Finset V) :
    dot (r^k*r^k) (rect (k := k) A B) (rect C D) =
      mass r (A ∩ C)^k * mass r (B ∩ D)^k := by
  rw [← dot_box,← dot_box]
  unfold dot rect
  rw [Fintype.sum_prod_type]
  have part (a b : Fin k → V) :
      box A a * box B b * (box C a * box D b) =
        box A a * box C a * (box B b * box D b) := by ring
  simp_rw [part]
  simp_rw [← mul_sum, ← sum_mul]
  ring

def moment₂ (r : ℚ) (k : ℕ) (A : I → Finset V) (B C : Finset V) :=
  avg (fun i => mass r (B \ A i)^k * mass r (C \ A i)^k)

private theorem read_pair (r : ℚ) (k : ℕ) (A : I → Finset V) (B C : Finset V) :
    dot (r^k*r^k) (rect (k := k) B C) (mixPair A) = moment₂ r k A B C := by
  have eq (U : Finset V) (i : I) : U ∩ (A i)ᶜ = U \ A i := by ext; simp
  unfold mixPair moment₂
  rw [dot_avg_right]
  simp_rw [dot_rect,eq]

private theorem energy_pair (r : ℚ) (k : ℕ) (A : I → Finset V) :
    dot (r^k*r^k) (mixPair (k := k) A) (mixPair A) = energy r (k+k) A := by
  unfold mixPair
  rw [dot_avg_left,energy_eq]
  simp_rw [dot_avg_right,dot_rect,compl_union,pow_add]

private theorem pair_shift (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    {f : V → V} (pr : Nearly G r e f) (k : ℕ) (x : V) (A : Finset V) :
    |mass r (G x \ A)^k - mass r (G (f x) \ A.image f)^k| ≤ k*(4*e) := by
  have h : 0 ≤ 4*e := by linarith only [d.error]
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add,add_comm ((k:ℚ)*(4*e))]
  · apply pow_shift k (mass_nonneg d.pos.le _) (d.max _) (mass_nonneg d.pos.le _) (d.max _) h
    linarith only [mass_diff r (G x) A,mass_diff r (G (f x)) (A.image f),
      pr.row x A,hi x,d.degree (f x),d.error]
  · apply pow_shift k (mass_nonneg d.pos.le _) (d.max _) (mass_nonneg d.pos.le _) (d.max _) h
    linarith only [mass_diff r (G x) A,mass_diff r (G (f x)) (A.image f),
      reverse_row d hi pr x A,hi (f x),d.degree x]

theorem avg_abs_diff [Nonempty I] {a b : I → ℚ} {t : ℚ} (h : ∀ i, |a i-b i| ≤ t) :
    |avg a - avg b| ≤ t := by
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add']
  · exact avg_le_add fun i => by linarith only [(abs_sub_le_iff.mp (h i)).1]
  · exact avg_le_add fun i => by linarith only [(abs_sub_le_iff.mp (h i)).2]

private theorem pair_image [Nonempty I] (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    {f : V → V} (pr : Nearly G r e f) (k : ℕ) (x y : V) (A : I → Finset V) :
    |moment₂ r k A (G x) (G y) -
      moment₂ r k (fun i => (A i).image f) (G (f x)) (G (f y))| ≤ 8*k*e := by
  have prod {a b c d : ℚ} (ha : 0 ≤ a) (ua : a ≤ 1) (hd : 0 ≤ d) (ud : d ≤ 1)
      (ab : |a-c| ≤ k*(4*e)) (cd : |b-d| ≤ k*(4*e)) : |a*b-c*d| ≤ 8*k*e := by
    rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd]
    linarith only [mul_le_of_le_one_left (abs_nonneg (b-d)) ua,
      mul_le_of_le_one_right (abs_nonneg (a-c)) ud,ab,cd]
  apply avg_abs_diff
  intro i
  exact prod (pow_nonneg (mass_nonneg d.pos.le _) _)
    (pow_le_one₀ (mass_nonneg d.pos.le _) (d.max _)) (pow_nonneg (mass_nonneg d.pos.le _) _)
    (pow_le_one₀ (mass_nonneg d.pos.le _) (d.max _))
    (pair_shift d hi pr k x (A i)) (pair_shift d hi pr k y (A i))

private theorem descend_pair {n : ℕ} [Nonempty (Fin n)] (d : Data G r p e ρ 0)
    (hi : ∀ x, mass r (G x) ≤ p+e) {f : V → V} (pr : Nearly G r e f)
    (hη : 0 < η) (hη' : η ≤ 1) (small : 200*(k:ℚ)*e ≤ η^2)
    (A : Fin n → Finset V) (x y : V)
    (gap : η < |moment₂ r k A (G x) (G y) - moment₂ r k A (G (f x)) (G (f y))|) :
    energy r (k+k) (Fin.append A (fun i => (A i).image f)) + η^2/32 ≤
      energy r (k+k) A := by
  let B := fun i => (A i).image f
  let C := rect (k := k) (G (f x)) (G (f y))
  have unit : dot (r^k*r^k) C C ≤ 1 := by
    unfold C
    rw [dot_rect]
    exact (mul_le_of_le_one_left (pow_nonneg (mass_nonneg d.pos.le _) _)
      (pow_le_one₀ (mass_nonneg d.pos.le _) (d.max _))).trans
      (pow_le_one₀ (mass_nonneg d.pos.le _) (d.max _))
  have diff : η/2 ≤ |dot (r^k*r^k) C (mixPair A) - dot (r^k*r^k) C (mixPair B)| := by
    unfold C B
    rw [read_pair,read_pair]
    have a := abs_sub_le (moment₂ r k A (G x) (G y))
      (moment₂ r k (fun i => (A i).image f) (G (f x)) (G (f y)))
      (moment₂ r k A (G (f x)) (G (f y)))
    rw [abs_sub_comm (moment₂ r k A (G (f x)) (G (f y)))]
    linarith only [a,gap,pair_image d hi pr k x y A,small,
      mul_le_mul_of_nonneg_left hη' hη.le,hη]
  have drop : energy r (k+k) (Fin.append A B) + η^2/16 ≤
      (energy r (k+k) A + energy r (k+k) B)/2 := by
    rw [← energy_pair,← energy_pair,← energy_pair]
    have pos := mul_self_nonneg (r^k)
    rcases le_total (dot (r^k*r^k) C (mixPair A)) (dot (r^k*r^k) C (mixPair B)) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at diff
      have join : mixPair (k := k) (Fin.append A B) =
          fun t => (mixPair A t+mixPair B t)/2 :=
        funext fun t => avg_join A B (fun U => rect Uᶜ Uᶜ t)
      rw [join]
      exact midpoint pos hη.le _ _ C unit (by linarith only [diff])
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at diff
      have join : mixPair (k := k) (Fin.append A B) =
          fun t => (mixPair B t+mixPair A t)/2 := by
        funext t
        rw [add_comm (mixPair B t)]
        exact avg_join A B (fun U => rect Uᶜ Uᶜ t)
      rw [join,add_comm (dot _ (mixPair A) (mixPair A))]
      exact midpoint pos hη.le _ _ C unit (by linarith only [diff])
  have inc : energy r (k+k) B ≤ energy r (k+k) A + ((k+k:ℕ):ℚ)*e :=
    energy_image d.pos d.total pr d.error _ A
  rw [Nat.cast_add] at inc
  change energy r (k+k) (Fin.append A B) + _ ≤ _
  linarith only [drop,inc,small,sq_nonneg η]

/-- There exists a short sequence of words such that moving any two states simultaneously
by a single letter changes no pair-product average by more than η. -/
theorem smooth_pair (d : Data G r p e ρ 0) (hi : ∀ x, mass r (G x) ≤ p+e)
    (approx : ∀ z, Nearly G r e (fun x => M.step x z))
    (hη : 0 < η) (hη' : η ≤ 1) (small : 200*(k:ℚ)*e ≤ η^2)
    (hT : 32 < (T:ℚ)*η^2) (S : Finset V) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ T) ∧
      ∀ z x y, |moment₂ r k (family M S w) (G x) (G y) -
        moment₂ r k (family M S w) (G (M.step x z)) (G (M.step y z))| ≤ η := by
  by_contra! fail
  have build (t : ℕ) (ht : t ≤ T) :
      ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ t) ∧
        energy r (k+k) (family M S w) + t*η^2/32 ≤ 1 := by
    induction t with
    | zero =>
      refine ⟨1, by decide, fun _ => [], fun _ => le_rfl, ?_⟩
      simpa using energy_upper d.pos d.total (k+k) (family M S (fun _ : Fin 1 => []))
    | succ t ih =>
      obtain ⟨n, hn, w, len, old⟩ := ih (by omega)
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨z, x, y, gap⟩ := fail n hn w (fun i => (len i).trans (by omega))
      have drop := descend_pair d hi (approx z) hη hη' small (family M S w) x y gap
      refine ⟨n+n, by omega, Fin.append w (fun i => w i ++ [z]), ?_, ?_⟩
      · intro i
        refine Fin.addCases (m := n) (n := n) ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact (len j).trans (Nat.le_succ _)
        · intro j
          rw [Fin.append_right, List.length_append, List.length_singleton]
          exact Nat.add_le_add_right (len j) 1
      · rw [family_join, Nat.cast_succ]
        linarith only [old, drop]
  obtain ⟨_, _, w, _, bound⟩ := build T le_rfl
  linarith only [bound, hT, energy_nonneg d.pos (k+k) (family M S w)]

end CernyOscillation
