module

public import Cerny.Onset

/-!
# Extremal Problem for Lower Bounds on Family Intersection Fractions

Consider a family F covering vertices nearly uniformly. Truncate the intersection mass
with a set A at threshold t and average over all indices. When this average is too small,
a quadratic term selects a witnessing set.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

def t : ℚ := 1/10^7
def slack : ℚ := 1/10^5
def gap : ℚ := 1/10^14
def tiny : ℚ := 1/10^60

def miss (r : ℚ) (A B : Finset V) := max 0 (t-mass r (A ∩ B))

def deficit (r : ℚ) (F : I → Finset V) (A : Finset V) :=
  avg fun i => miss r A (F i)

def merit (r : ℚ) (F : I → Finset V) (A : Finset V) :=
  t*mass r A + gap*mass r A^2 + mass r (univ : Finset V)*deficit r F A

def Legal (r a : ℚ) (A : Finset V) : Prop :=
  t ≤ mass r A ∧ mass r A ≤ mass r (univ : Finset V)-a+t

structure Sample (M : DFA α V) (r a : ℚ) (F : I → Finset V) (K : ℕ) : Prop where
  pos : 0 < r
  unit : 2*r ≤ gap
  total : 1/2 ≤ mass r (univ : Finset V)
  top : mass r (univ : Finset V) ≤ 1
  low : 1/10 ≤ a
  large : ∀ i, a ≤ mass r (F i) + tiny
  flat : ∀ U, a * mass r U ≤ mass r (univ : Finset V) *
    avg (fun i => mass r (U ∩ F i)) + tiny
  keep : ∀ w : List α, w.length ≤ K → ∀ U, mass r U ≤ mass r (piece M U w) + tiny
  shift : ∀ w : List α, w.length ≤ K → ∀ U, deficit r F U ≤ deficit r F (piece M U w) + tiny

structure Extreme (r a : ℚ) (F : I → Finset V) (A : Finset V) : Prop where
  best : ∀ U, Legal r a U → merit r F U ≤ merit r F A
  big : t*(mass r (univ : Finset V)+t-a+slack) < merit r F A
  bot : 8/10^6 ≤ mass r A
  ceiling : mass r A + 10*gap ≤ mass r (univ : Finset V)-a+t

omit [Nonempty I] in
theorem Sample.max (h : Sample M r a F K) (U : Finset V) : mass r U ≤ 1 :=
  (mass_mono h.pos.le (subset_univ U)).trans h.top

omit [Nonempty I] in
theorem Sample.square (h : Sample M r a F K) (U : Finset V) : mass r U^2 ≤ 1 :=
  pow_le_one₀ (mass_nonneg h.pos.le _) (h.max U)

theorem Sample.choose (h : Sample M r a F K) (ok : Legal r a Z)
    (bad : t*(μ+t-a+slack) < t*mass r Z+μ*deficit r F Z) :
    ∃ A, Extreme r a F A := by
  classical
  let sets := (univ : Finset (Finset V)).filter (Legal r a)
  have hz : Z ∈ sets := mem_filter.mpr ⟨mem_univ _,ok⟩
  obtain ⟨A,ha,le⟩ := exists_max_image sets (merit r F) ⟨Z,hz⟩
  obtain ⟨lo,hi⟩ := (mem_filter.mp ha).2
  have high : t*(μ+t-a+slack) < merit r F A := by
    apply lt_of_lt_of_le _ (le Z hz)
    unfold merit
    linarith only [bad,mul_nonneg (show 0 ≤ gap by norm_num [gap]) (sq_nonneg (mass r Z))]
  refine ⟨A,fun U hu => le U (mem_filter.mpr ⟨mem_univ _,hu⟩),high,?_,?_⟩
  · have each (i : I) :
        mass r A * miss r A (F i) + t*mass r (A ∩ F i) ≤ t*mass r A := by
      unfold miss
      rw [max_def]
      split
      · linarith only [mul_nonneg (sub_nonneg.mpr lo) (mass_nonneg h.pos.le (A ∩ F i))]
      linarith only [mul_le_mul_of_nonneg_left
          (mass_mono h.pos.le (inter_subset_left (s₁ := A) (s₂ := F i)))
          (by norm_num [t] : 0 ≤ t)]
    have sum := avg_upper each
    rw [avg_add,avg_mul_left,avg_mul_left] at sum
    have l : (μ*deficit r F A + t*a - t*μ)*mass r A ≤ t*tiny := by
      unfold deficit
      linarith only [mul_le_mul_of_nonneg_left sum (mass_nonneg h.pos.le (univ : Finset V)),
        mul_le_mul_of_nonneg_left (h.flat A) (by norm_num [t] : 0 ≤ t)]
    have bound : μ*deficit r F A + t*a - t*μ ≤ tiny := by
      apply le_of_mul_le_mul_right _ (show 0 < mass r A from lt_of_lt_of_le (by norm_num [t]) lo)
      linarith only [l,mul_le_mul_of_nonneg_right lo (by norm_num [tiny] : 0 ≤ tiny)]
    unfold merit at high
    unfold t gap tiny slack at *
    linarith only [high,bound,h.square A]
  · have each (i : I) : miss r A (F i) ≤ μ-a+t-mass r A+tiny := by
      unfold miss
      refine max_le (by linarith only [hi,show 0 ≤ tiny by norm_num [tiny]]) ?_
      linarith only [mass_union r A (F i),h.large i,mass_mono h.pos.le (subset_univ (A ∪ F i))]
    have l : μ*deficit r F A ≤ μ-a+t-mass r A+tiny :=
      (mul_le_mul_of_nonneg_left (avg_upper each) (mass_nonneg h.pos.le (univ : Finset V))).trans
        (mul_le_of_le_one_left (by linarith only [hi,show 0 ≤ tiny by norm_num [tiny]]) h.top)
    unfold merit at high
    unfold t gap tiny slack at *
    linarith only [high,l,h.square A,hi]

omit [Nonempty I] in
theorem Sample.image (h : Sample M r a F K) (hw : w.length ≤ K) (U : Finset V) :
    merit r F U ≤ merit r F (piece M U w) + 4*tiny := by
  let B := piece M U w
  have small : mass r U-mass r B ≤ tiny := sub_le_iff_le_add'.mpr (h.keep w hw U)
  have sq := mul_le_mul small (show mass r U+mass r B ≤ 2 by linarith only [h.max U,h.max B])
    (add_nonneg (mass_nonneg h.pos.le _) (mass_nonneg h.pos.le _))
    (by norm_num [tiny] : 0 ≤ tiny)
  have point := mul_le_mul_of_nonneg_left (h.shift w hw U)
    (mass_nonneg h.pos.le (univ : Finset V))
  have top := mul_le_of_le_one_left (by norm_num [tiny] : 0 ≤ tiny) h.top
  unfold merit
  unfold B at small sq
  unfold t gap tiny at *
  linarith only [sq,small,point,top]

end CernyContact
