module

public import Cerny.HoleRank
public import Cerny.Weights
public import Cerny.Charges

/-!
# Two Time Scales on the Same Core

Scale word lengths by n². For core defect rate c, slightly past time c²/2 the merge
graph has minimum degree proportional to n; this time scale is used to avoid
neighborhoods at later times.
-/

@[expose] public section

namespace CernyWindows

open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution
open CernyExpansion CernyLinkExtrema CernyOnset CernyHoles
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s t u d J L n m R T : ℕ}

structure Scene (M : DFA α Q) (ι : X → Q) (π : Q → X) (v : List α) (J : ℕ) : Prop where
  ready : Ready J
  large : J^3 ≤ Fintype.card Q
  stable : Stable M v (2*resolution J+2) (divisions (resolution J)) J
  core : Core M ι π v
  sc : ∀ x y, ∃ w, M.evalFrom x w = y
  reset : Sync M

def Apart (M : DFA α Q) (ι : X → Q) (L : ℕ) (S : Finset X) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Merges M L (ι x) (ι y)

abbrev Window (M : DFA α Q) (ι : X → Q) (v : List α) (J L s t u d : ℕ) :=
  Calm M ι v (2*resolution J+2) (divisions (resolution J)) L s t u d

omit [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X] in
theorem Apart.earlier (h : Apart M ι L S) (le : T ≤ L) : Apart M ι T S :=
  fun x hx y hy ne hm => h x hx y hy ne (hm.mono le)

omit [Fintype X] [DecidableEq X] in
theorem Scene.size (f : Scene M ι π v J) : J ≤ Fintype.card Q := by
  have hj := f.ready.scale
  exact (show J ≤ J^3 by simpa using Nat.pow_le_pow_right (by omega : 0 < J) (show 1 ≤ 3 by decide)).trans f.large

omit [Fintype X] [DecidableEq X] in
theorem Scene.small (f : Scene M ι π v J) :
    (spanTime (Fintype.card Q) J v.length:ℚ)/(Fintype.card Q:ℚ)^2 ≤ 1/10^18 := by
  have hj := f.ready.scale
  have jp : 0 < J := by omega
  have np := jp.trans_le f.size
  apply le_trans _ f.ready.tiny
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast f.stable.bounded

theorem Scene.window (f : Scene M ι π v J) (big : spanTime (Fintype.card Q) J v.length ≤ L) :
    ∃ s t u d, Window M ι v J L s t u d := by
  have hj := f.ready.scale
  exact calm f.stable ((resolution_pos (by omega : 0 < J)).trans_le (le_divisions _))
    (by omega) f.core f.sc big

theorem Scene.time (f : Scene M ι π v J) (cal : Window M ι v J L s t u d)
    (hs : 1 < S.card) (ind : Apart M ι L S) :
    let n := Fintype.card Q
    let c := defect n (Fintype.card X)
    (L:ℚ)/(n:ℚ)^2 ≤ c^2/2+(1+c)*((d:ℚ)/n)/2+7/10^18 := by
  have jk : J ≤ resolution J := by have := (switching f.ready.scale).trans (coarse J); omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
  have h := CernyFibreTime.time (by decide : 0 < precision) f.ready.fine jk
    (f.ready.long.trans jk) (f.ready.long.trans f.size)
    f.core f.sc f.reset f.stable cal (ind x hx y hy ne)
  norm_num only [precision,Nat.cast_ofNat,Nat.cast_pow] at h
  exact h

theorem Scene.base (f : Scene M ι π v J)
    (hs : 1 < S.card) (big : Fintype.card Q ≤ S.card*J) (ind : Apart M ι L S) :
    let n := Fintype.card Q
    let c := defect n (Fintype.card X)
    let y := defect n S.card-(1+c)/2
    (L:ℚ)/(n:ℚ)^2 ≤ c^2/2+(1+c)*max 0 y + 1/10^16 := by
  intro n c y
  have cr : 0 ≤ c := defect_nonneg _ _
  have pos := le_max_left 0 y
  by_cases long : spanTime n J v.length ≤ L
  · obtain ⟨s,t,u,d,cal⟩ := f.window long
    have hj := f.ready.scale
    have j : 0 < J := by omega
    have np := j.trans_le f.size
    have jk := (switching hj).trans (coarse J)
    have mn := Fintype.card_le_of_surjective _ f.core.onto
    have sn := (card_le_univ S).trans mn
    have e := disparity (by omega) f.stable f.core f.sc f.reset cal S
      (big.trans (Nat.mul_le_mul_left _ (by omega : J ≤ resolution J))) ind
    have deg : (d:ℚ)/n ≤ 2*max 0 y + 3*(1/(J:ℚ)) := by
      rcases lt_or_ge (defect n S.card) ((1+c)/2-1/(J:ℚ)) with l|l
      · have lo := small_degree np mn sn j jk e l
        have z := small_fraction np j jk (d := d) (by omega)
        linarith only [z,pos,show 0 ≤ 1/(J:ℚ) by positivity]
      · have hi := large_degree np mn sn j jk e l
        have he := le_max_right 0 y
        unfold y c n defect at *
        linarith only [hi,he]
    have bound := f.time cal hs ind
    change (L:ℚ)/(n:ℚ)^2 ≤ c^2/2+(1+c)*((d:ℚ)/n)/2+7/10^18 at bound
    linarith only [bound,mul_le_mul_of_nonneg_left deg (show 0 ≤ 1+c by linarith),
      mul_le_mul_of_nonneg_right (show c ≤ 1 from defect_le_one np _) (show 0 ≤ 1/(J:ℚ) by positivity),
      f.ready.tiny]
  have h := div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr (not_le.mp long).le)
    (show 0 ≤ (n:ℚ)^2 by positivity)
  linarith only [h.trans f.small,sq_nonneg c,mul_nonneg (show 0 ≤ 1+c by linarith) pos]

theorem Scene.dense (f : Scene M ι π v J) (cal : Window M ι v J L s t u d)
    (hs : 1 < S.card) (ind : Apart M ι L S)
    (late : defect (Fintype.card Q) (Fintype.card X)^2/2+10/10^18 <
      (L:ℚ)/(Fintype.card Q:ℚ)^2) : lower ≤ (d:ℚ)/Fintype.card Q := by
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have h := f.time cal hs ind
  dsimp only at h
  norm_num only [lower,precision,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [late,h,mul_le_mul_of_nonneg_right (defect_le_one np (Fintype.card X))
    (show 0 ≤ (d:ℚ)/Fintype.card Q by positivity)]

def length (n m R : ℕ) := (n-m)^2/2 + n^2/10^16 + R

theorem bounds (np : 0 < n) (hn : precision ≤ n)
    (lim : (R:ℚ)/(n:ℚ)^2 ≤ 1/10^18) (m : ℕ) :
    let l := (n-m)^2/2 + n^2/10^16
    R ≤ l ∧ defect n m^2/2 + 10/10^18 < (l:ℚ)/(n:ℚ)^2 ∧
      (↑(l+R):ℚ)/(n:ℚ)^2 ≤ defect n m^2/2 + 1/10^15 := by
  intro l
  have small : 10^18 ≤ n^2 := hn.trans (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul] at lim
  have b : R*10^18 ≤ n^2 := by exact_mod_cast lim
  have lo : 2*l*10^18 > (n-m)^2*10^18 + 2*10*n^2 := by
    unfold l
    linarith only [small, Nat.lt_mul_div_succ ((n-m)^2) (show 0 < 2 by decide),
      Nat.lt_mul_div_succ (n^2) (show 0 < 10^16 by decide)]
  have hi : 2*(l+R)*10^15 ≤ (n-m)^2*10^15 + 2*n^2 := by
    unfold l
    linarith only [b,Nat.div_mul_le_self ((n-m)^2) 2,Nat.div_mul_le_self (n^2) (10^16),
      Nat.zero_le R]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_left _ _)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 10^16)).mpr
      ((Nat.mul_le_mul_left _ (by decide : 10^16 ≤ 10^18)).trans b)
  · unfold defect
    field_simp
    have q : 2*(l:ℚ)*10^18 > (↑(n-m):ℚ)^2*10^18 + 2*10*(n:ℚ)^2 := by exact_mod_cast lo
    linarith only [q]
  · unfold defect
    field_simp
    have q : 2*(↑(l+R):ℚ)*10^15 ≤ (↑(n-m):ℚ)^2*10^15 + 2*(n:ℚ)^2 := by exact_mod_cast hi
    linarith only [q]

theorem Scene.avoid (f : Scene M ι π v J) (cal : Window M ι v J L s t u d)
    (hs : 1 < S.card) (ind : Apart M ι L S)
    (big : mass (1/(Fintype.card Q:ℚ)) (univ : Finset X) + 1/10^9 ≤
      3*mass (1/(Fintype.card Q:ℚ)) S)
    (le : length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length) ≤ s) :
    let n := Fintype.card Q
    let ℓ := length n (Fintype.card X) (spanTime n J v.length)
    Holes M ι (1/(n:ℚ)) ℓ (s-ℓ) (1/10^24) := by
  intro n ℓ
  let m := Fintype.card X
  let R := spanTime n J v.length
  let l := (n-m)^2/2 + n^2/10^16
  have j := f.ready.scale
  have jp : 0 < J := by omega
  have np := jp.trans_le f.size
  obtain ⟨rl,time,_⟩ := bounds np (f.ready.fine.trans f.size) f.small m
  obtain ⟨s',t',u',d',mid⟩ := f.window rl
  have len : l+R ≤ s := le
  have ll : l ≤ L := by have := cal.width; have := cal.inside; omega
  have deg := f.dense mid hs (ind.earlier ll) time
  have high := f.dense cal hs ind (time.trans_le
    (div_le_div_of_nonneg_right (by exact_mod_cast ll) (by positivity)))
  have fam := covered f.ready f.large f.stable f.core f.sc cal high S ind
  obtain ⟨data,_⟩ := setup j f.large (coarse J) f.stable f.core mid
  refine create (u := s') (γ := pairError) f.core f.sc data.pos data.total
    (by norm_num [pairError]) (by norm_num [error]) ?_ fam ?_ ?_ ?_ le
  · norm_num [error,pairError]
  · unfold error pairError
    linarith only [big]
  · intro x
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (deg.trans (data.degree x))
      (by norm_num [pairError] : 0 ≤ pairError))
    norm_num [error,lower,precision,pairError]
  · have h : s' ≤ l := ((Nat.le_add_left _ _).trans_eq mid.width).trans mid.inside
    have b : n + v.length ≤ R := span_large jp _ _
    change s'+n+v.length ≤ l+R
    omega

end CernyWindows
