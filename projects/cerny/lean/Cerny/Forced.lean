module

public import Cerny.Guarded
public import Cerny.Efficient

/-!
# Rank Drop Forced by a Stable Suffix

Let g be the ratio of the suffix rank to the initial core size.
With remaining time window y, the normalized rank drop is approximately at least 4(3g−1)y².
For g ≤ 1/2, the factor 4 increases to 2/(2g−1/2).
-/

@[expose] public section

namespace CernyBudget

def Admissible (g β : ℚ) : Prop := 4 ≤ β ∧ (β = 4 ∨ β*(2*g-1/2) ≤ 2)

theorem base_admissible (g : ℚ) : Admissible g 4 := ⟨le_rfl,Or.inl rfl⟩

def Forced (x y g q : ℚ) : Prop :=
  ∀ β, Admissible g β → β*(3*g-1)*q^2 ≤ x-y+1/10^8

structure Protected (D : ℚ → ℚ → Prop) (e c : ℚ) (R : ℕ → ℚ) (g : ℚ)
    extends Rule D e c R where
  low : 667/2000 ≤ g
  stay : ∀ i : ℕ, (i:ℚ)*delay c ≤ 1 → g ≤ R i+1/10^16
  force : ∀ u, Witness D c u → ∀ i : ℕ, (i+1:ℚ)*delay c ≤ u →
    Forced (R i) (R (i+1)) g (u-(i+1:ℚ)*delay c)

end CernyBudget

namespace CernyCutAverage

open Finset CernyExpansion CernyBudget CernyLinkExtrema
variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H q x y g m : ℚ} {J K : ℕ}
variable {A P Y : Finset V}

theorem normalization (h : Tests M G r p e J K)
    (hm : mass r (univ : Finset V) = m) (lo : 1/2 ≤ m)
    (live : Protect M r J P Y H) (avail : 1/10000 ≤ mass r P)
    (high : m*(3*g-1)+mass r P ≤ 3*H+3/10^18)
    (loss : D = m*(x-y)+1/10^24) (hd : 0 ≤ D) (sz : mass r Y = m*x)
    (cap : ∀ v ∈ Y, mass r (G v ∩ Y) ≤ D)
    (start : 1/3 ≤ g) (stay : g ≤ x+1/10^16)
    (pos : 0 ≤ q) (small : q ≤ 1/6) (deg : 2*m*q ≤ p) :
    Forced x y g q := by
  have mp : 0 < m := by linarith only [lo]
  have mq := mul_nonneg mp.le pos
  have up := mul_le_mul_of_nonneg_left small mp.le
  have unit := hm.symm.le.trans h.data.total
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2) lo 2
  have sq' := pow_le_pow_left₀ mp.le unit 2
  intro β hb
  obtain ⟨wp,budget⟩ := hb
  rcases budget with rfl|price
  · have a := h.force live hd cap avail mq (by linarith only [deg])
      (by rw [hm]; linarith only [up,lo])
    rw [hm,loss] at a
    have b := mul_le_mul_of_nonneg_right high (sq_nonneg (m*q))
    have l := mul_le_mul_of_nonneg_right (show 6*(m*q) ≤ m by linarith only [up])
      (mul_nonneg mq (sub_nonneg.mpr live.1))
    have k := pow_le_pow_left₀ mq (show m*q ≤ 1 by linarith only [up,unit]) 2
    have big := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2) lo 3
    apply le_of_mul_le_mul_left _ (show 0 < m^3 by positivity)
    linarith only [a,b,l,k,big,sq']
  have sy : m*g ≤ mass r Y+1/10^15 := by
    linarith only [sz,unit,mul_le_mul_of_nonneg_left stay mp.le]
  have use := h.efficient hm lo live avail high hd sy cap pos small deg start wp price
  apply le_of_mul_le_mul_left _ mp
  linarith only [use,loss,lo]

end CernyCutAverage

namespace CernyWindows
open Finset CernyRanks CernyIntervals CernyDegree CernyTransport CernyReturn
open CernyThreshold CernyRates CernyGreedy CernyResolution CernyExpansion
open CernyLinkExtrema CernyOnset CernyHoles CernyBudget
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v : List α} {S : Finset X}
variable {s t u d J L n m R T ℓ j i : ℕ} {x y c a b : ℚ}

local notation "N" => Fintype.card Q
local notation "C" => defect (Fintype.card Q) (Fintype.card X)
local notation "W" => spanTime (Fintype.card Q) J v.length
local notation "E" => length (Fintype.card Q) (Fintype.card X) (spanTime (Fintype.card Q) J v.length)
local notation "e" => (1/(Fintype.card Q:ℚ))

open CernySurvival CernyCutAverage
variable {g : List α}
local notation "Rstar" => (1-defect (Fintype.card Q) (Finset.card (states M g)))/(1-defect (Fintype.card Q) (Fintype.card X))

variable {F : ℕ → X → X}

local notation "RR" => fun j => size e F j / (1-C)


omit [DecidableEq X] in
theorem Scene.shorter (f : Scene M ι π v J) (h : i*delay C ≤ 1) : i*E ≤ N^2 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have tp : 0 < tail C := by
    rw [tail,← one_pow 2,sq_sub_sq]
    exact mul_pos (by linarith only [defect_nonneg N (Fintype.card X)]) (sub_pos.mpr f.lt)
  have hi : (↑(i*E):ℚ)/(N:ℚ)^2 ≤ 1 := (f.step i).trans
    ((mul_le_of_le_one_left tp.le h).trans (sub_le_self _ (sq_nonneg C)))
  rw [div_le_one (by positivity)] at hi
  exact_mod_cast hi

theorem Scene.stay (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (p : Path M ι ℓ F) (h : i*ℓ ≤ N^2) :
    (Rstar) ≤ (RR) i + 1/10^16 := by
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  obtain ⟨w,hw,real⟩ := p.real i
  have eq : states M (v ++ w) = (Finset.univ.image (F i)).image ι := by
    rw [states,run_append]
    change run M (states M v) w = _
    rw [← f.core.range_eq,run,image_image,image_image]
    simp only [Function.comp_def,real]
  have le : (states M (v ++ w ++ g)).card ≤ (Finset.univ.image (F i)).card := by
    rw [states,run_append]
    change (run M (states M (v ++ w)) g).card ≤ _
    rw [eq,run]
    exact card_image_le.trans card_image_le
  have len : (v ++ w).length ≤ 6*N^2 := by
    rw [List.length_append]
    have := f.short
    omega
  have b := f.fraction ((dur.2 _ len).trans (Nat.add_le_add_right le _))
  dsimp only
  rw [defect_eq np (card_le_univ _),CernyHoles.size,norm_mass,← sub_le_iff_le_add',← sub_div,
    div_le_iff₀ hp]
  linarith only [b,small]

theorem Scene.protected (f : Scene M ι π v J) (dur : Durable M J g)
    (small : C ≤ 1/2) (p : Path M ι E F) (low : 667/2000 ≤ (Rstar)) :
    Protected (Due M ι J) e C (RR) (Rstar) := by
  have rule := f.rule small p
  refine ⟨rule,low,fun _ h => f.stay dur small p (f.shorter h),?_⟩
  intro y wit i paid
  have h : (↑(i+1):ℚ)*delay C ≤ y := by push_cast; exact paid
  have pay : (i:ℚ)*delay C ≤ y := by linarith only [paid,rule.toModel.delay_pos]
  obtain ⟨x,q,due,late,big⟩ := wit
  have top := late.trans (rule.range due big).le
  obtain ⟨S,L,hs,_,ind,rfl,rfl⟩ := due
  have hp : 0 < 1-C := sub_pos.mpr f.lt
  obtain ⟨s,t,u,d,cal,_,step⟩ := f.now hs ind h late
  obtain ⟨s',t',u',d',earlier,degree,time⟩ := f.then_window hs ind h late
  obtain ⟨δ,dat⟩ := f.tests earlier
  rw [Nat.succ_mul] at time step
  have holes := f.avoid cal hs ind (by rw [f.univ,f.mass_eq]; linarith only [big,small]) (by omega)
  have room : i*E+s' ≤ s-E := by
    have close : L ≤ s+W := cal.close
    omega
  obtain ⟨P,H,hsz,key,live⟩ := f.guard dur
  have real : Realizes M ι (N^2) (F i) := by
    obtain ⟨w,hw,l⟩ := p.real i
    exact ⟨w,hw.trans (f.shorter (pay.trans (by linarith))),l⟩
  have bigP : 1/10000 ≤ mass e P := by
    linarith only [hsz,key,small,mul_le_mul_of_nonneg_left low hp.le]
  let Y := Finset.univ.image (F i)
  let D := CernyHoles.size e F i-CernyHoles.size e F (i+1)+1/10^24
  have hd : 0 ≤ D := add_nonneg (sub_nonneg.mpr (p.mono dat.data.pos.le i)) (by norm_num)
  have up (z : X) (hz : z ∈ Y) : mass e (graph M ι s' z ∩ Y) ≤ D := by
    obtain ⟨a,ha,cost⟩ := CernyHoles.remove dat.data.pos.le holes (p.real i) room z hz
    have le : CernyHoles.size e F (i+1) ≤ mass e (Finset.univ.image a) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.min _ _ ha)) dat.data.pos.le
    unfold D CernyHoles.size Y at *
    linarith only [le,cost]
  rw [Nat.cast_succ] at degree
  have stay := f.stay dur small p (f.shorter (pay.trans (by linarith)))
  refine normalization dat f.univ (by linarith) (live _ real) bigP key ?_ hd ?_ up
    (by linarith only [low]) stay (sub_nonneg.mpr paid) ?_ (by linarith only [degree])
  · dsimp only [D]
    field_simp
  · dsimp only [CernyHoles.size]
    rw [mul_div_cancel₀ _ hp.ne']
  · linarith only [top,mul_nonneg (by positivity : (0:ℚ) ≤ i+1) rule.toModel.delay_pos.le]

end CernyWindows
