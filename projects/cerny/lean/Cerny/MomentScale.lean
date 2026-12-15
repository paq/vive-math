module

public import Cerny.PositivePart

/-!
# Stabilizing Truncated Degree Averages

Measure degrees d into images of a set B and make the variation of average max(0, t−d) small.
The required word length depends only on the precision, not on the number of vertices.
-/

@[expose] public section

namespace CernyPositivePart

open Finset CernyExpansion CernyLinkExtrema CernyOscillation

def Scale (J : ℕ) : Prop :=
  ∃ (m k : ℕ) (B η : ℚ),
    (∀ n : ℕ, Control (Fin n) (fun a x => poly m ((a+x)/2)) k B) ∧
    0 < η ∧ η ≤ 1 ∧ 2/((m:ℚ)+1)+2*B*η+2*(1/(J:ℚ)) ≤ 1/10^70 ∧
    200*(∑ i ∈ range (k+1), (i:ℚ))*(1/(J:ℚ)) ≤ η^2 ∧
    32*((range (k+1)).card:ℚ) < J*η^2

theorem scale : ∃ J₀ : ℕ, ∀ J ≥ J₀, Scale J := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2:ℚ)*10^72)
  obtain ⟨k,B,h⟩ := (built m).control
  have hb := (h 0).1
  let η := 1/((B+1)*10^72)
  have he : 0 < η := by unfold η; positivity
  let L := range (k+1)
  let A := ∑ i ∈ L, (i:ℚ)
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt ((200*A+32*(L.card:ℚ))/η^2+10^72)
  refine ⟨j,fun J hJ => ⟨m,k,B,η,h,he,?_,?_,?_,?_⟩⟩
  · unfold η
    rw [div_le_one (by positivity)]
    linarith
  all_goals
    have cmp := hj.trans_le (Nat.cast_le.mpr hJ)
    have jp : (10:ℚ)^72 < J := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) cmp
    have jj : (0:ℚ) < J := by linarith
  · have q : 2/((m:ℚ)+1) ≤ 1/10^72 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith only [hm])
    have a : B*η ≤ 1/10^72 := by
      unfold η
      field_simp
      linarith
    have r : 1/(J:ℚ) ≤ 1/10^72 := one_div_le_one_div_of_le (by norm_num) jp.le
    linarith only [q,a,r]
  all_goals
    have u := (div_lt_iff₀ (by positivity : 0 < η^2)).mp
      ((le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 10^72)).trans_lt cmp)
  · change 200*A*(1/(J:ℚ)) ≤ η^2
    rw [← mul_div_assoc,div_le_iff₀ jj]
    linarith only [u,Nat.cast_nonneg (α := ℚ) L.card]
  · change 32*(L.card:ℚ) < J*η^2
    linarith only [u,ha]

variable {α V : Type*} [Fintype V] [DecidableEq V] {M : DFA α V}
variable {G : V → Finset V} {r p e t : ℚ} {J : ℕ}

def cut (r t : ℚ) (G : V → Finset V) (B : Finset V) (x : V) :=
  max 0 (t-mass r (G x ∩ B))

private theorem sandwich (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (high : ∀ x, mass r (G x) ≤ p+e) (ht : 0 ≤ t) (unit : t ≤ 1)
    (m : ℕ) (B : Finset V) (x : V) :
    let z := 2*poly m ((t-p+mass r (G x \ B))/2)
    cut r t G B x ≤ z ∧ z ≤ cut r t G B x + (2/((m:ℚ)+1)+e) := by
  have a := h.degree x
  have b := h.limit.trans h.total
  have u := h.max (G x \ B)
  have ge := mass_nonneg h.pos.le (G x \ B)
  have v := mass_diff r (G x) B
  have ap := approx m (x := (t-p+mass r (G x \ B))/2) (by linarith) (by linarith [h.le])
  dsimp only [cut]
  obtain ⟨l,_,w⟩ := ap
  refine ⟨max_le ?_ ?_,?_⟩
  · linarith only [(le_max_left _ _).trans l]
  · linarith only [(le_max_right _ _).trans l,a,v]
  rw [show (2:ℚ)/((m:ℚ)+1) = 2*(1/((m:ℚ)+1)) by ring]
  rw [max_def] at w
  split at w
  · linarith only [w,high x,v,le_max_right 0 (t-mass r (G x ∩ B))]
  · linarith only [w,h.error,le_max_left 0 (t-mass r (G x ∩ B))]

theorem balanced_all (s : Scale J) (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (high : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (one : ∀ x y, ∃ z, M.step x z = y)
    (pr : ∀ z, Nearly G r e (fun x => M.step x z))
    (B : Finset V) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ J) ∧
      ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∀ x y, avg (fun i => cut r t G (B.image (fun q => M.evalFrom q (w i))) x) ≤
        avg (fun i => cut r t G (B.image (fun q => M.evalFrom q (w i))) y) + 1/10^30 := by
  obtain ⟨m,k,K,η,ctrl,pos,ub,err,small,count⟩ := s
  let L := range (k+1)
  have sum : 0 ≤ (∑ i ∈ L, (i:ℚ)) := by positivity
  have budget : 100*(∑ i ∈ L, (i:ℚ))*e ≤ η^2 := by
    change 200*(∑ i ∈ L, (i:ℚ))*(1/(J:ℚ)) ≤ η^2 at small
    linarith only [small,mul_le_mul_of_nonneg_left he sum]
  obtain ⟨n,hn,w,len,osc⟩ := moments L h.pos h.total (fun x => ⟨h.degree x,high x⟩)
    one pr h.error pos ub budget count B
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A (i) := B.image (fun q => M.evalFrom q (w i))
  let z (x i) := mass r (G x \ A i)
  refine ⟨n,hn,w,len,?_⟩
  intro t ht unit x y
  let H (x i) := poly m ((t-p+z x i)/2)
  have low : avg (fun i => cut r t G (A i) x) ≤ 2*avg (H x) := by
    rw [← avg_mul_left]
    exact avg_mono fun i => (sandwich h high ht unit m (A i) x).1
  have up : 2*avg (H y) ≤ avg (fun i => cut r t G (A i) y) + (2/((m:ℚ)+1)+e) := by
    rw [← avg_mul_left]
    exact avg_le_add fun i => (sandwich h high ht unit m (A i) y).2
  have bound := (ctrl n).2 (t-p) (by linarith only [h.limit,h.total,ht]) (by linarith only [h.le,unit])
    (z x) (z y) (fun _ => 1) (fun _ => 1) η pos.le (by
      intro j le
      have mem := mem_range.mpr (Nat.lt_succ_of_le le)
      simp only [Gap,mul_one,abs_le]
      exact ⟨neg_le_sub_iff_le_add.mpr (osc _ mem y x),
        sub_le_iff_le_add'.mpr (osc _ mem x y)⟩)
  simp only [Gap,mul_one] at bound
  have b : avg (H x) - avg (H y) ≤ K*η := le_trans (le_abs_self _) bound
  change avg (fun i => cut r t G (A i) x) ≤ avg (fun i => cut r t G (A i) y)+1/10^30
  linarith only [low,up,b,err,he]

theorem balanced (s : Scale J) (h : Data G r p e ((1/(J:ℚ))^2) 0)
    (high : ∀ x, mass r (G x) ≤ p+e) (he : e ≤ 2*(1/(J:ℚ)))
    (one : ∀ x y, ∃ z, M.step x z = y)
    (pr : ∀ z, Nearly G r e (fun x => M.step x z))
    (B : Finset V) (ht : 0 ≤ t) (unit : t ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → List α, (∀ i, (w i).length ≤ J) ∧
      ∀ x y, avg (fun i => cut r t G (B.image (fun q => M.evalFrom q (w i))) x) ≤
        avg (fun i => cut r t G (B.image (fun q => M.evalFrom q (w i))) y) + 1/10^16 := by
  obtain ⟨n,hn,w,len,osc⟩ := balanced_all s h high he one pr B
  exact ⟨n,hn,w,len,fun x y => (osc t ht unit x y).trans (add_le_add le_rfl (by norm_num))⟩

theorem Scale.precise (s : Scale J) : 2*(1/(J:ℚ)) ≤ 1/10^30 := by
  obtain ⟨m,k,B,η,ctrl,pos,_,err,_⟩ := s
  linarith only [err,mul_nonneg (ctrl 0).1 pos.le,
    show 0 ≤ (2:ℚ)/((m:ℚ)+1) by positivity]

end CernyPositivePart
