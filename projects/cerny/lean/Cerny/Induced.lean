module

public import Cerny.Forced

/-!
# Internal edge count of an image containing an independent set

A shifted independent set A remains inside the image Y of the return map.
If every vertex has internal degree at most D, the total number of directed edges
is at most |Y|D. Since every edge must meet Y ∖ A, it is further at most 2(|Y|−|A|)D.
We combine this upper bound with two lower bounds.
-/

@[expose] public section

namespace CernyCutAverage

open Finset CernyExpansion CernyLinkExtrema CernyOscillation CernyPositivePart CernyReturn
open scoped Classical

variable {α V : Type*} [DecidableEq V] [Fintype V] {M : DFA α V}
variable {G : V → Finset V} {r p e t D H L : ℚ} {J K : ℕ}
variable {A P Y B : Finset V}
local notation "μ" => mass r (univ : Finset V)

omit [Fintype V] in
theorem links_partition (G : V → Finset V) (r : ℚ) (sub : A ⊆ Y) (B : Finset V) :
    links r G Y B = links r G (Y \ A) B + links r G A B := by
  unfold links
  rw [← mul_add,sum_sdiff sub]

omit [Fintype V] in
theorem links_independent (hr : 0 ≤ r) (sym : ∀ x y, y ∈ G x ↔ x ∈ G y)
    (sub : A ⊆ Y) (ind : ∀ x ∈ A, ∀ y ∈ A, y ∉ G x)
    (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D) :
    links r G Y Y ≤ 2*(mass r Y-mass r A)*D := by
  have emp : links r G A A = 0 := by
    have row (x : V) (hx : x ∈ A) : G x ∩ A = ∅ :=
      eq_empty_of_forall_notMem fun y hy => ind x hx y (mem_inter.mp hy).2 (mem_inter.mp hy).1
    rw [links,sum_eq_zero (fun x hx => by rw [row x hx]; simp [mass]),mul_zero]
  have up := links_upper hr (G := G) (Y \ A) Y (fun x hx => cap x (mem_sdiff.mp hx).1)
  have up' : links r G (Y \ A) A ≤ mass r (Y \ A)*D := by
    apply links_upper hr
    intro x hx
    exact (mass_mono hr (inter_subset_inter (Subset.refl _) sub)).trans (cap x (mem_sdiff.mp hx).1)
  have eq := mass_diff r Y A
  rw [inter_eq_right.mpr sub] at eq
  rw [links_partition G r sub Y,links_flip sym A Y,links_partition G r sub A,emp]
  linarith only [up,up',congrArg (fun x => x*D) eq]

theorem Tests.padded_links (h : Tests M G r p e J K) (live : Protect M r J P Y H)
    (hd : 0 ≤ D) (limit : D ≤ 1/2) (cap : ∀ x ∈ Y, mass r (G x ∩ Y) ≤ D)
    (size : 1/10000 ≤ mass r P) (large : 1/2 ≤ μ)
    (non : 0 ≤ L) (space : μ/2 ≤ mass r Y + L)
    (ht : 0 ≤ t) (tp : 2*t ≤ p) (small : 6*t ≤ μ) :
    mass r P*t^2 + μ*t*(H-mass r P/2) ≤ μ*(links r G Y Y+L*D)+4/10^12 := by
  obtain ⟨A,sub,half,extra,each⟩ := h.pad live hd limit cap size non space
  have data := h.data
  have unit : t ≤ 1 := by linarith only [small,data.total]
  have low (w : List α) (hw : w.length ≤ J) :
      H*t-links r G Y A-4/10^18 ≤
      score r t G (A.image (fun x => M.evalFrom x w)) P := by
    let f := fun x => M.evalFrom x w
    let U := P ∩ Y.image f
    have m : H ≤ mass r U + 1/10^18 := live.2 w hw
    have le : links r G U (A.image f) ≤ links r G (Y.image f) (A.image f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => mass_nonneg data.pos.le _)) data.pos.le
    have up := le.trans (links_image data.pos.le f Y A (fun _ => (h.short w hw).row _ _))
    have l := (CernyCutAverage.lower (G := G) data.pos.le U (A.image f) t).trans
      (mono data.pos.le inter_subset_left)
    linarith only [l,mul_le_mul_of_nonneg_right m ht,unit,up,h.he,h.tiny,
      mul_le_mul_of_nonneg_right (data.max Y) data.error]
  have sc := h.almost_half half large ht tp small
  have up := spread h.scale data h.hi h.he h.one h.short h.pos h.tiny A P ht unit low
  have rest : links r G (A \ Y) Y ≤ mass r (A \ Y) * (D+3/10^13) := by
    apply links_upper data.pos.le
    intro x hx
    exact each _ (mem_sdiff.mp hx).1
  rw [links_flip data.sym Y A,links_partition G r sub Y] at up
  have pad := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right extra hd) (mass_nonneg data.pos.le (univ : Finset V))
  have ep := mul_le_mul data.total (data.max (A \ Y))
    (mass_nonneg data.pos.le _) (by norm_num : (0:ℚ) ≤ 1)
  linarith only [up,pad,ep,mul_le_mul_of_nonneg_left rest (mass_nonneg data.pos.le (univ : Finset V)),
    mul_le_mul_of_nonneg_left sc (mass_nonneg data.pos.le P),data.max P,data.total]

variable {x y m q g u : ℚ}

theorem Tests.induced_force (h : Tests M G r p e J K)
    (hm : mass r (univ : Finset V) = m) (lo : 1/2 ≤ m)
    (live : Protect M r J P Y H) (avail : 1/10000 ≤ mass r P)
    (high : m*(3*g-1)+mass r P ≤ 3*H+3/10^18)
    (loss : D = m*(x-y)+1/10^24) (hd : 0 ≤ D) (sz : mass r Y = m*x)
    (cap : ∀ v ∈ Y, mass r (G v ∩ Y) ≤ D)
    (sub : A ⊆ Y) (ind : ∀ x ∈ A, ∀ y ∈ A, y ∉ G x) (big : m*u ≤ mass r A)
    (start : 0 ≤ u) (limit : x ≤ 2/3) (stay : 1/3 ≤ y)
    (pos : 0 ≤ q) (small : q ≤ 1/6) (deg : 2*m*q ≤ p)
    (non : 0 ≤ L) (up : L ≤ 1) (space : 1/2 ≤ x+L) :
    2*(3*g-1)*q^2 ≤ (2*(x-u)+L)*(x-y)+1/10^9 := by
  have mp : 0 < m := by linarith only [lo]
  have mq := mul_nonneg mp.le pos
  have unit := hm.symm.le.trans h.data.total
  have mt := mul_le_mul_of_nonneg_left small mp.le
  have mag : D ≤ 1/2 := by
    linarith only [loss,unit,mul_le_mul_of_nonneg_left limit mp.le,
      mul_le_mul_of_nonneg_left stay mp.le]
  have pad : μ/2 ≤ mass r Y + m*L := by
    rw [hm,sz]
    linarith only [mul_le_mul_of_nonneg_left space mp.le]
  have a := h.padded_links live hd mag cap avail (by rw [hm]; exact lo)
    (mul_nonneg mp.le non) pad mq (by linarith only [deg]) (by rw [hm]; linarith only [mt])
  rw [hm] at a
  have b := mul_le_mul_of_nonneg_right high (sq_nonneg (m*q))
  have l := mul_le_mul_of_nonneg_right (show 6*(m*q) ≤ m by linarith only [mt])
    (mul_nonneg mq (sub_nonneg.mpr live.1))
  have k := pow_le_pow_left₀ mq (show m*q ≤ 1 by linarith only [mt,unit]) 2
  have low := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2) lo 3
  have w : links r G Y Y ≤ 2*(m*x-m*u)*D := by
    have v := links_independent h.data.pos.le h.data.sym sub ind cap
    rw [sz] at v
    linarith only [v,mul_le_mul_of_nonneg_right big hd]
  have u₁ : m^2 * (2*(x-u)+L) ≤ 3 := by
    linarith only [mul_le_mul_of_nonneg_left limit (sq_nonneg m),mul_nonneg (sq_nonneg m) start,
      mul_le_mul_of_nonneg_left up (sq_nonneg m),pow_le_pow_left₀ mp.le unit 2]
  have combined := a.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add w le_rfl) mp.le) le_rfl)
  rw [loss] at combined
  apply le_of_mul_le_mul_left _ (show 0 < m^3 by positivity)
  linarith only [combined,b,l,k,low,u₁]

theorem Tests.induced_warm (h : Tests M G r p e J K)
    (hm : mass r (univ : Finset V) = m) (lo : 1/2 ≤ m)
    (loss : D = m*(x-y)+1/10^24) (hd : 0 ≤ D) (sz : mass r Y = m*x)
    (cap : ∀ v ∈ Y, mass r (G v ∩ Y) ≤ D)
    (sub : A ⊆ Y) (ind : ∀ x ∈ A, ∀ y ∈ A, y ∉ G x) (big : m*u ≤ mass r A)
    (start : 0 ≤ u) (deg : 2*m*q ≤ p)
    {z : ℚ} (pos : 0 ≤ z) (small : z ≤ 2*q) (le : z ≤ x) :
    z*(2*(x-1/2+q)-z) ≤ 2*(x-u)*(x-y)+1/10^20 := by
  have mp : 0 < m := by linarith only [lo]
  have unit := hm.symm.le.trans h.data.total
  have bound : m*z ≤ p := (mul_le_mul_of_nonneg_left small mp.le).trans (by linarith only [deg])
  have avail : m*z ≤ mass r Y := by rw [sz]; exact mul_le_mul_of_nonneg_left le mp.le
  have data : Data G r p e ((1/(J:ℚ))^2) (m*z) :=
    {h.data with ge := mul_nonneg mp.le pos,le := bound}
  have a := pollard data h.keep h.long h.one h.sync avail avail
  have w := links_independent h.data.pos.le h.data.sym sub ind cap
  have cut : links r G Y Y ≤ 2*(m*x-m*u)*D := by
    rw [sz] at w
    linarith only [w,mul_le_mul_of_nonneg_right big hd]
  rw [hm,sz] at a
  have l : m*x ≤ 1 := by rw [← sz]; exact h.data.max _
  rw [loss] at cut
  apply le_of_mul_le_mul_left _ (pow_pos mp 2)
  linarith only [a,cut,mul_le_mul_of_nonneg_left deg (mul_nonneg mp.le pos),
    l,mul_nonneg mp.le start,pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2) lo 2,
    pow_le_pow_left₀ (by positivity) h.tiny 2]

end CernyCutAverage

namespace CernyBudget

/-- Also specify a lower bound r on the independent-set fraction in the witness at time a. -/
def Level (D : ℚ → ℚ → Prop) (c a r : ℚ) : Prop :=
  1/3 ≤ r ∧ ∃ x t, D x t ∧ a ≤ height c t ∧ (1-c)*(1/3+1/10^8) < 1-x ∧ (1-c)*r ≤ 1-x

theorem Level.witness {D : ℚ → ℚ → Prop} {c a r : ℚ} (f : Level D c a r) :
    Witness D c a := by
  obtain ⟨_,x,t,due,late,big,_⟩ := f
  exact ⟨x,t,due,late,big⟩

theorem Witness.level {D : ℚ → ℚ → Prop} {c a : ℚ} (f : Witness D c a) (hi : c ≤ 1) :
    Level D c a (1/3) := by
  obtain ⟨x,t,due,late,big⟩ := f
  exact ⟨le_rfl,x,t,due,late,big,by linarith only [hi,big]⟩

structure Induced (x y g q r : ℚ) : Prop where
  warm : ∀ z, 0 ≤ z → z ≤ 2*q → z ≤ x → z*(2*(x-1/2+q)-z) ≤ 2*(x-r)*(x-y)+1/10^20
  force : x ≤ 2/3 → ∀ L, 0 ≤ L → L ≤ 1 → 1/2 ≤ x+L →
    2*(3*g-1)*q^2 ≤ (2*(x-r)+L)*(x-y)+1/10^9

def Control (D : ℚ → ℚ → Prop) (c : ℚ) (R : ℕ → ℚ) (g : ℚ) : Prop :=
  ∀ a r, Level D c a r → ∀ i : ℕ, (i+1:ℚ)*delay c ≤ a →
    Induced (R i) (R (i+1)) g (a-(i+1:ℚ)*delay c) r

end CernyBudget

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


theorem Scene.control (f : Scene M ι π v J) (dur : Durable M J g) (small : C ≤ 1/2)
    (p : Path M ι E F) (low : 667/2000 ≤ (Rstar)) :
    Control (Due M ι J) C (RR) (Rstar) := by
  have rule := f.rule small p
  intro y r wit i paid
  have h : (↑(i+1):ℚ)*delay C ≤ y := by push_cast; exact paid
  have pay : (i:ℚ)*delay C ≤ y := by linarith only [paid,rule.toModel.delay_pos]
  obtain ⟨rp,x,q,due,late,big,ratio⟩ := wit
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
  have move : (i+1)*E ≤ N^2 := f.shorter (by
    rw [Nat.cast_succ]
    linarith only [paid,top])
  have stay : 1/3 ≤ (RR) (i+1) := by
    linarith only [f.stay dur small p move,low]
  let A := S.image (F i)
  have sub : A ⊆ Y := image_subset_image (subset_univ _)
  have time' : i*E+s' ≤ L := by omega
  have inj : Set.InjOn (F i) ↑S := by
    intro x hx y hy eq
    by_contra ne
    exact ind x hx y hy ne ((p.real i).pull (by rw [eq]; exact Merges.refl _ _ _) time')
  have sep (x : X) (hx : x ∈ A) (z : X) (hz : z ∈ A) : z ∉ graph M ι s' x := by
    obtain ⟨x,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hb,rfl⟩ := mem_image.mp hz
    intro h
    obtain ⟨ne,m⟩ := mem_graph.mp h
    exact ind x ha z hb (fun eq => ne (congrArg _ eq.symm)) ((p.real i).pull m time')
  have massA : (1-C)*r ≤ mass e A := by
    rw [show mass e A = mass e S by unfold A mass; rw [card_image_iff.mpr inj],f.mass_eq]
    linarith only [ratio]
  have loss : D = (1-C)*((RR) i-(RR) (i+1))+1/10^24 := by
    dsimp only [D]
    field_simp
  have sz : mass e Y = (1-C)*(RR) i := (mul_div_cancel₀ _ hp.ne').symm
  have hl : 1/2 ≤ 1-C := by linarith only [small]
  have deg : 2*(1-C)*(y-(i+1:ℚ)*delay C) ≤ (d':ℚ)/N := by linarith only [degree]
  have non : 0 ≤ r := by linarith only [rp]
  refine ⟨fun _ => dat.induced_warm f.univ hl loss hd sz up sub sep massA non deg,?_⟩
  intro limit L
  exact dat.induced_force f.univ hl (live _ real) bigP key loss hd sz up sub sep massA non
    limit stay (sub_nonneg.mpr paid)
      (by linarith only [top,mul_nonneg (by positivity : (0:ℚ) ≤ i+1) rule.toModel.delay_pos.le])
      deg (L := L)

end CernyWindows
