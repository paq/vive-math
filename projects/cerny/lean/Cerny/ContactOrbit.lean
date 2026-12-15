module

public import Cerny.ContactSeed

/-!
# Moving Each Sample While Preserving Extremality

Construct an automaton whose letters are short return words moving each state to each other state.
Fixing the initial word and averaging again over this automaton ensures that the intersection
with the extremal set meets the threshold for every sample.
-/

@[expose] public section

namespace CernyContact

open Finset CernyExpansion CernyOscillation CernyLinkExtrema
open scoped Classical

variable {α V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable {M : DFA α V} {G : V → Finset V} {r a p e : ℚ} {K J : ℕ}
variable {A B C D U Z : Finset V} {F : I → Finset V} {w v : List α}

local notation "μ" => mass r (univ : Finset V)

open CernySparseCover CernyCoverage CernyOnset CernyResolution

variable {τ η : ℚ} {k : ℕ} {S : Finset V}

local notation "A₀" => first r G τ S
local notation "B₀" => seed r G τ S
variable {H : V → V → List α}

def walk (M : DFA α V) (H : V → V → List α) : DFA (V × V) V :=
  ⟨fun x q => M.evalFrom x (H q.1 q.2),M.start,∅⟩

def write (H : V → V → List α) (u : List (V × V)) := u.flatMap (fun q => H q.1 q.2)

omit [Fintype V] [DecidableEq V] in
theorem eval_write (M : DFA α V) (H : V → V → List α) (x : V) (u : List (V × V)) :
    (walk M H).evalFrom x u = M.evalFrom x (write H u) := by
  induction u generalizing x with
  | nil => simp [write]
  | cons a u ih =>
    rw [DFA.evalFrom_cons,ih]
    simp [walk,write,DFA.evalFrom_of_append]

omit [Fintype V] [DecidableEq V] in
theorem time_write (hw : ∀ x y, (H x y).length ≤ 2*J) (u : List (V × V)) :
    (write H u).length ≤ 2*J*u.length := by
  induction u with
  | nil => simp [write]
  | cons q u ih =>
    unfold write at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (hw q.1 q.2)

omit [Nonempty I] in
theorem Sample.hold (h : Sample M r a F (room J)) (ex : Extreme r a F U)
    (hw : ∀ x y, (H x y).length ≤ 2*J)
    (near : ∀ x y, mass r (piece M U (H x y) \ U) ≤ gap)
    (u : List (V × V)) (hu : u.length ≤ J) :
    mass r (piece M U (write H u) \ U) ≤ gap := by
  induction u with
  | nil => simp [write,piece,mass,gap]
  | cons q u ih =>
    have bound : (write H (q :: u)).length ≤ room J := by
      unfold room
      rw [sq,← Nat.mul_assoc]
      exact (time_write hw _).trans (Nat.mul_le_mul_left _ hu)
    rw [show write H (q :: u) = H q.1 q.2 ++ write H u from List.flatMap_cons] at bound ⊢
    exact h.compose ex bound (near _ _) (ih (by simpa using (Nat.le_of_succ_le hu)))

/-- First construct samples from the independent set. -/
theorem Source.sample (s : Source M r p e τ η k J G S)
    (ready : Ready J) (big : 1/2 ≤ μ) (ha : 1/10 ≤ mass r S)
    (one : ∀ x y, ∃ z, M.step x z = y) :
    ∃ n : ℕ, 0 < n ∧ ∃ W : Fin n → List α, (∀ i, (W i).length ≤ limit J) ∧
      Sample M r (mass r S) (family M B₀ W) (room J) := by
  have d := s.data
  obtain ⟨n,hn,W,len,osc⟩ := CernyOscillation.smooth d.pos d.total
    (fun x => ⟨d.degree x,s.high x⟩) one (fun z => s.pr [z] (by simp)) d.error
    s.scale.power s.scale.precision s.scale.bounded (s.scale.costs s.err).1 s.scale.steps A₀
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have large := s.enough
  unfold error at large
  apply balanced ready.moments d ready.scale s.pr s.err big ha (d.max S)
    (by linarith only [large]) hn W len
  have lim := limit_le ready.scale
  have short : J ≤ limit J := Nat.le_add_right _ _
  exact s.spread (fun i x => M.evalFrom x (W i)) (fun i => s.pr _ (by have := len i; omega)) osc

/-- Move one sample again while preserving the extremal set. -/
theorem Source.hit (s : Source M r p e τ η k J G S)
    (ready : Ready J) (hj : classes ≤ J)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M)
    (h : Sample M r (mass r S) F (room J)) (ex : Extreme r (mass r S) F U)
    (short : w.length ≤ limit J) : t ≤ mass r (U ∩ piece M B₀ w) := by
  have d := s.data
  have hk := ready.scale
  have big : 2*J+1 ≤ room J := by unfold room; nlinarith
  choose H time act hold using h.return_word ex (by omega) one sync
  have hw (x y) : (H x y).length ≤ 2*J := (time x y).trans (by omega)
  have step (x y : V) : ∃ z, (walk M H).step x z = y := ⟨(x,y),act x y⟩
  have lim := limit_le hk
  have good (q : V × V) : Nearly G r e (fun x => (walk M H).step x q) :=
    s.pr (H q.1 q.2) (by have := hw q.1 q.2; omega)
  obtain ⟨n,hn,W,len,osc⟩ := CernyOscillation.smooth d.pos d.total
    (fun x => ⟨d.degree x,s.high x⟩) step good d.error s.scale.power s.scale.precision
    s.scale.bounded (s.scale.costs s.err).1 s.scale.steps (piece M A₀ w)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T (i : Fin n) (x : V) := M.evalFrom x (w ++ write H (W i))
  have le (i : Fin n) : (write H (W i)).length ≤ room J := by
    unfold room
    rw [sq,← Nat.mul_assoc]
    exact (time_write hw _).trans (Nat.mul_le_mul_left _ (len i))
  have near (i : Fin n) : Nearly G r e (T i) :=
    s.pr (w ++ write H (W i)) (by rw [List.length_append]; have := le i; omega)
  have cmp (i : Fin n) :
      (piece M A₀ w).image (fun q => (walk M H).evalFrom q (W i)) = (A₀).image (T i) := by
    simp [T,piece,eval_write,DFA.evalFrom_of_append,image_image,Function.comp_def]
  simp_rw [cmp] at osc
  have spread := s.spread T near osc U
  have top (i : Fin n) : mass r (U ∩ (B₀).image (T i)) ≤ mass r (U ∩ piece M B₀ w)+2*gap := by
    let v := write H (W i)
    let B := piece M B₀ w
    have eq : (B₀).image (T i) = piece M B v := piece_append M B₀ w v
    rw [eq]
    have q : mass r (piece M U v \ U) ≤ gap := h.hold ex hw hold _ (len i)
    have near : mass r (U \ piece M U v) ≤ gap := by
      have a := h.reverse ex (le i) (show (@List.nil α).length ≤ room J by simp)
      have eq : piece M U [] = U := by simp [piece]
      rw [eq] at a
      exact a q
    have sub : U ∩ piece M B v ⊆ (piece M U v ∩ piece M B v) ∪ (U \ piece M U v) := by
      intro z hz
      obtain ⟨l,r⟩ := mem_inter.mp hz
      by_cases hz : z ∈ piece M U v
      · exact mem_union_left _ (mem_inter.mpr ⟨hz,r⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨l,hz⟩)
    have cap : mass r (piece M U v ∩ piece M B v) ≤ mass r (U ∩ B) + tiny :=
      mass_image_inter d.pos.le (fun x => M.evalFrom x v) (h.keep v (le i)) U B
    change mass r (U ∩ piece M B v) ≤ mass r (U ∩ B)+2*gap
    linarith only [mass_mono d.pos.le sub,mass_union r (piece M U v ∩ piece M B v) (U \ piece M U v),
      mass_nonneg d.pos.le ((piece M U v ∩ piece M B v) ∩ (U \ piece M U v)),near,cap,
      show tiny ≤ gap by norm_num [tiny,gap]]
  have up := (mul_le_mul_of_nonneg_left (avg_upper top)
    (mass_nonneg d.pos.le (univ : Finset V))).trans
    (mul_le_of_le_one_left (add_nonneg (mass_nonneg d.pos.le _)
      (by norm_num [gap] : 0 ≤ 2*gap)) d.total)
  have low := mul_le_mul h.low ex.bot (by norm_num) (mass_nonneg d.pos.le _)
  unfold t gap at *
  linarith only [low,spread,up]

theorem Source.bound (s : Source M r p e τ η k J G S)
    (ready : Ready J) (hj : classes ≤ J)
    (one : ∀ x y, ∃ z, M.step x z = y) (sync : CernyReturn.Sync M)
    {W : I → List α} (short : ∀ i, (W i).length ≤ limit J)
    (h : Sample M r (mass r S) (family M B₀ W) (room J))
    (ok : Legal r (mass r S) Z) :
    t*mass r Z + μ*deficit r (family M B₀ W) Z ≤ t*(μ+t-mass r S+slack) := by
  by_contra! bad
  obtain ⟨U,ex⟩ := h.choose ok bad
  have zero : deficit r (family M B₀ W) U ≤ 0 := by
    apply avg_upper
    intro i
    exact max_le le_rfl (sub_nonpos.mpr (s.hit ready hj one sync h ex (short i)))
  have big := ex.big
  unfold merit at big
  have sq := h.square U
  have l := ex.ceiling
  have sign := mul_nonpos_of_nonneg_of_nonpos (mass_nonneg h.pos.le (univ : Finset V)) zero
  unfold t gap at big l
  unfold slack at big
  linarith only [big,l,sign,sq]

end CernyContact
