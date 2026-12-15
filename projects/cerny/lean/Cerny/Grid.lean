module

public import Cerny.Endpoints

/-!
# Verifying Defect-Time Rectangles

Let the defect range be [L,U]. Estimate the cost assuming an independent-set witness exists
at the lower endpoint x and does not exist at the upper endpoint b. The table records the
indices and integration breakpoints used for verification, and coefficient inequalities are decided over rationals.
-/

@[expose] public section

namespace CernyBudget

variable {D : ℚ → ℚ → Prop} {e c u y b h r T z k l g : ℚ} {R : ℕ → ℚ}

namespace Grid

variable {g₀ : ℚ}

/-- Required conclusion over the entire rectangle. -/
def Works (g₀ : ℚ) (L U x b : ℕ) : Prop :=
  ∀ {D : ℚ → ℚ → Prop} {e c g : ℚ} {R : ℕ → ℚ}, Repeated D e c R g →
    g₀ < g → val L ≤ c → c ≤ val U →
    Witness D c (val x) → ¬Witness D c (val b) → Covers D e c g goal

/-- Round the required time upward; the necessary inequalities are re-checked during verification. -/
def tick (U : ℕ) := ((delay (val U)*600000000).ceil).toNat

def remSq (x w i n : ℕ) :=
  squares (val x-(i+n:ℚ)*val w) (val w) n

def ceiling (x w j : ℕ) :=
  let n := x/w-j
  let q := remSq x w j n
  (val (warm x w j) + 4*q + n/10^8 + 1/10^16)/(1+12*q)

def Entry (x w j : ℕ) : Prop :=
  ((j:ℚ)+(↑(x/w-j):ℚ))*val w ≤ val x
  deriving Decidable

theorem rank_le {x w j : ℕ} (f : Repeated D e c R g) (wit : Witness D c (val x))
    (le : delay c ≤ val w) (paid : Entry x w j) : g ≤ ceiling x w j := by
  let n := x/w-j
  have time : (j:ℚ)*val w ≤ val x := by
    unfold Entry at paid
    linarith only [paid,mul_nonneg (Nat.cast_nonneg (x/w-j)) (val_nonneg w)]
  have a := f.toProtected.later wit (base_admissible g) le (i := j) (m := n) paid
  have b := warm_le f.toProtected wit le time
  have q : 0 ≤ remSq x w j n := squares_nonneg _ _ _
  refine (le_div_iff₀ (by positivity : 0 < 1+12*remSq x w j n)).mpr ?_
  unfold required at a
  unfold remSq
  unfold n at *
  linarith only [a,b]

/-- Once G is established as an upper bound on g, choose a coefficient valid across the entire interval. -/
def multiplier (G : ℚ) := if 1/3 ≤ G ∧ G ≤ 1/2 then 2/(2*G-1/2) else 4

theorem choose_multiplier {G : ℚ} (high : g ≤ G) : Admissible g (multiplier G) := by
  unfold multiplier
  split
  next bound =>
    have hp : 0 < 2*G-1/2 := by linarith only [bound.1]
    constructor
    · rw [le_div_iff₀ hp]; linarith only [bound.2]
    right
    exact (mul_le_mul_of_nonneg_left (by linarith only [high] : 2*g-1/2 ≤ 2*G-1/2)
      (by positivity : 0 ≤ 2/(2*G-1/2))).trans_eq (div_mul_cancel₀ _ hp.ne')
  next => exact base_admissible _

/-- Verification conditions when using a quadratic bound in the second half. -/
def CheckArc (g₀ : ℚ) (L U x b w H Z i m K₀ K₁ Θ : ℕ) (G : ℚ) : Prop :=
  let a := val x
  let δ := val w
  let n := x/w-(i+m)
  let p := 2*(a-δ)
  let s := val (warm x w i)
  let q := remSq x w (i+m) n
  let endpt := Endpoint (multiplier G) (val L) (val U) (val b) (val H) (val Z)
    δ ((1-p)^m) (δ/p) s q (val Θ) i m n
  δ < a ∧ (i:ℚ)*δ ≤ a ∧ val b ≤ 1/4-val Z ∧
    ((i:ℚ)+m)*δ ≤ 1/4-val Z ∧
    (n = 0 ∨ ((↑(i+m):ℚ)+n)*δ ≤ a) ∧
    Balanced (val b) (val Z) δ ((1-p)^m) (val Θ) i m ∧
    endpt g₀ (val K₀) ∧ endpt G (val K₁)
  deriving Decidable

theorem checked_arc {L U x b w H Z i m K₀ K₁ Θ : ℕ} {G : ℚ} (f : Repeated D e c R g)
    (gt : g₀ < g) (up : g ≤ G) (low : val L ≤ c) (high : c ≤ val U)
    (wit : Witness D c (val x)) (none : ¬Witness D c (val b))
    (le : delay c ≤ val w) (stop : val H ≤ val b) (last : val b ≤ 1/6)
    (ok : CheckArc g₀ L U x b w H Z i m K₀ K₁ Θ G) : Covers D e c g goal := by
  obtain ⟨lt,first,hi,time,paid,bal,a₀,a₁⟩ := ok
  obtain ⟨k,yes⟩ := interpolate gt up a₀ a₁
  exact use_endpoint f (val_nonneg L) low high wit none le
    (warm_le f.toProtected wit le first) (val_nonneg H) stop last hi (val_nonneg Z)
    lt time paid (choose_multiplier up) bal yes

inductive Method where
  | plain
  | arc (Z i m K₀ K₁ Θ : ℕ)

def cost (g₀ : ℚ) (L U x b w H : ℕ) (G : ℚ) : Method → Bool
  | .plain => decide (price (val L) (val U) G (bendArea (val b) (val H) G (val w)) ≤ goal)
  | .arc Z i m k₀ k₁ θ => decide (CheckArc g₀ L U x b w H Z i m k₀ k₁ θ G)

def check (g₀ : ℚ) (L U x b j H : ℕ) (how : Method) : Bool :=
  let w := tick U
  let G := ceiling x w j
  decide (val U ≤ 1/2 ∧ delay (val U) ≤ val w ∧ val b ≤ 1/6 ∧ val H ≤ val b ∧
    Entry x w j) && (decide (G ≤ g₀) || cost g₀ L U x b w H G how)

theorem sound {L U x b j H : ℕ} {how : Method}
    (ok : check g₀ L U x b j H how = true) : Works g₀ L U x b := by
  intro D e c g R f gt low high wit none
  obtain ⟨data,choice⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,limit,up,stop,paid⟩ := of_decide_eq_true data
  have le := delay_le f.toRule.toModel high small limit
  have gmax := rank_le f wit le paid
  rcases Bool.or_eq_true_iff.mp choice with bad|ok
  · exact (gt.not_ge (gmax.trans (of_decide_eq_true bad))).elim
  cases how with
  | plain =>
    have gp : 0 ≤ ceiling x (tick U) j := by linarith only [gmax,f.low]
    exact f.toRule.toModel.cover (val_nonneg L) low high gmax gp
      (f.toRule.bent f.curved le none gp (val_nonneg H) stop up) (of_decide_eq_true ok)
  | arc Z i m k₀ k₁ θ =>
    exact checked_arc (Z := Z) (i := i) (m := m) (K₀ := k₀) (K₁ := k₁) (Θ := θ)
      f gt gmax low high wit none le stop up (of_decide_eq_true ok)

/-- Internal nodes of the division represent bisection, while leaves specify integration breakpoints and iteration counts. -/
inductive Division where
  | cutC (left right : Division)
  | cutTime (left right : Division)
  | leaf (j H : ℕ) (how : Method)

def valid (g₀ : ℚ) : Division → ℕ → ℕ → ℕ → ℕ → Bool
  | .cutC p q, L, U, x, b =>
    valid g₀ p L ((L+U)/2) x b && valid g₀ q ((L+U)/2) U x b
  | .cutTime p q, L, U, x, b =>
    valid g₀ p L U x ((x+b)/2) && valid g₀ q L U ((x+b)/2) b
  | .leaf j H how, L, U, x, b => check g₀ L U x b j H how

theorem covers {t : Division} {L U x b : ℕ}
    (ok : valid g₀ t L U x b = true) : Works g₀ L U x b := by
  induction t generalizing L U x b with
  | leaf j H how => exact sound (j := j) (H := H) (how := how) ok
  | cutC p q left right =>
    rw [valid,Bool.and_eq_true] at ok
    intro D e c g R f gt low high wit none
    rcases le_total c (val ((L+U)/2)) with h|h
    · exact left ok.1 f gt low h wit none
    exact right ok.2 f gt h high wit none
  | cutTime p q left right =>
    rw [valid,Bool.and_eq_true] at ok
    intro D e c g R f gt low high wit none
    by_cases mid : Witness D c (val ((x+b)/2))
    · exact right ok.2 f gt low high mid none
    exact left ok.1 f gt low high wit mid

end Grid
end CernyBudget
