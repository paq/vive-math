module

public import Cerny.FibreTotal
public import Cerny.Degree
public import Cerny.BlockTransport
public import Mathlib.Tactic.FieldSimp

/-!
# Bounding merge time by the product of fiber excesses

Examine the suffix of a shortest merge path starting from core states.
Both endpoints of each edge arise by applying the same prefix to the core.
On the image of a short word, lifts of merge edges on the core account for
most of the internal degree. We apply both conditions to the same graph.
-/

@[expose] public section

namespace CernyFibreTime

open Finset CernyRanks CernyTransport CernyThreshold CernyReturn CernyIntervals
open CernyConsensus CernyBlockCount CernyBlockTransport CernyDegree
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] {M : DFA α Q}
variable {x y : Q} {t d P J K L s u D R N : ℕ}

/-- Collect the path edges belonging to the merge graph at time t; all t trailing edges remain. -/
theorem suffix_graph {l : ℕ} (path : ShortestPath M l x y) (ht : t ≤ l) :
    ∃ H : Q → Finset Q, (∀ q r, r ∈ H q ↔ q ∈ H r) ∧
      (∀ q, H q ⊆ graph M id t q) ∧ 2*t ≤ (∑ q, (H q).card) ∧
      ∀ q r, r ∈ H q → ∃ i, ({q,r} : Finset Q) = {path.left i,path.right i} := by
  let H (q : Q) := (graph M id t q).filter fun r => ∃ i, ({q,r} : Finset Q) = path.edge i
  have symmetric (q r : Q) : r ∈ H q ↔ q ∈ H r := by
    simp only [H, mem_filter]
    rw [CernyTransport.sym M id t q r, pair_comm q r]
  refine ⟨H,symmetric,fun _ => filter_subset _ _,?_,fun _ _ h => (mem_filter.mp h).2⟩
  let f (i : Fin t) : Fin l := ⟨l-t+i.val, by omega⟩
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    simpa [f] using congrArg Fin.val he
  apply CernyBlockTransport.twice_le_sum symmetric (fun i => path.left (f i))
    (fun i => path.right (f i)) (fun i => path.distinct (f i)) (path.unique.comp inj)
  intro i
  refine mem_filter.mpr ⟨mem_graph.mpr ⟨(path.distinct _).symm,?_⟩,f i,rfl⟩
  exact (path.merge_at (f i)).mono (by simp only [f]; omega)

theorem along {X : Finset Q} (hsync : Sync M) (apart : ¬ Merges M t x y) (hx : x ∈ X) (hy : y ∈ X) :
    ∃ H : Q → Finset Q, (∀ q r, r ∈ H q ↔ q ∈ H r) ∧
      (∀ q, H q ⊆ graph M id t q) ∧ 2*t ≤ (∑ q, (H q).card) ∧
      ∀ q r, r ∈ H q → ∃ w, q ∈ run M X w ∧ r ∈ run M X w := by
  obtain ⟨w,p,hp⟩ := hsync
  have hit : ∃ l, Merges M l x y := ⟨w.length, w, le_rfl, (hp x).trans (hp y).symm⟩
  have h := Nat.find_spec hit
  have lt : t < Nat.find hit := lt_of_not_ge fun he => apart (h.mono he)
  have prev : ¬ Merges M (Nat.find hit - 1) x y := Nat.find_min hit (by omega)
  obtain ⟨P⟩ := shortestPath_exists h prev
  obtain ⟨H,symm,sub,time,trace⟩ := suffix_graph P lt.le
  refine ⟨H,symm,sub,time,?_⟩
  intro a b hab
  obtain ⟨i,eq⟩ := trace a b hab
  obtain ⟨l,r⟩ := P.inside hx hy i
  refine ⟨P.initial i,?_⟩
  have sub : ({a,b} : Finset Q) ⊆ run M X (P.initial i) := by
    rw [eq]
    exact insert_subset l (singleton_subset_iff.mpr r)
  exact ⟨sub (mem_insert_self _ _),sub (mem_insert_of_mem (mem_singleton_self _))⟩

variable [Fintype X] [DecidableEq X] {ι : X → Q} {π : Q → X} {v : List α}

omit [DecidableEq X] in
theorem inside (p : Core M ι π v)
    (high : ∀ x, (graph M ι (t + L) x).card ≤ d+2*D)
    (w : List α) (hw : w.length ≤ L) (z : Q)
    (hz : z ∈ run M (states M v) w) :
    (graph M id t z ∩ run M (states M v) w).card ≤ d + 2*D := by
  let f (x : X) := M.evalFrom (ι x) w
  have eq : run M (states M v) w = univ.image f := by
    rw [run,← p.range_eq,image_image]
    rfl
  rw [eq] at hz ⊢
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  apply le_trans _ (high x)
  apply card_le_card_of_surjOn f
  intro q hq
  obtain ⟨hg,hi⟩ := mem_inter.mp hq
  obtain ⟨y,_,rfl⟩ := mem_image.mp hi
  obtain ⟨ne,mg⟩ := mem_graph.mp hg
  change Merges M t (M.evalFrom (ι x) w) (M.evalFrom (ι y) w) at mg
  exact ⟨y,mem_graph.mpr ⟨fun e => ne (congrArg f e),mg.prepend w (by omega)⟩,rfl⟩

theorem thin {G : Q → Finset Q} {Γ : X → Finset X} {H : Q → Finset Q}
    (sub : ∀ q, H q ⊆ G q) (lift : ∀ q, Γ (π q) ⊆ whole π G q)
    (low : ∀ x, d ≤ (Γ x).card) (Y : Finset Q)
    (rank : Fintype.card X ≤ (Y.image π).card + D)
    (high : ∀ q ∈ Y, (G q ∩ Y).card ≤ d+2*D) : Thin π H Γ Y D := by
  have miss : (Y.image π)ᶜ.card ≤ D := by rw [card_compl]; omega
  refine ⟨miss,?_⟩
  intro q hq
  let V := (G q ∩ Y).filter fun r => π r ∈ Γ (π q)
  have le : (Γ (π q) ∩ Y.image π).card ≤ V.card := by
    apply card_le_card_of_surjOn π
    intro z hz
    obtain ⟨e,y⟩ := mem_inter.mp hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp y
    have g := mem_whole.mp (lift q e) (mem_block.mpr rfl)
    exact ⟨r,mem_filter.mpr ⟨mem_inter.mpr ⟨g,hr⟩,e⟩,rfl⟩
  have a := card_union_add_card_inter (Γ (π q)) (Y.image π)
  have b := card_le_univ (Γ (π q) ∪ Y.image π)
  have c : extra π H Γ q ∩ Y ⊆ (G q ∩ Y) \ V := by
    intro r hr
    obtain ⟨h,y⟩ := mem_inter.mp hr
    obtain ⟨e,z⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub q e,y⟩,fun t => z (mem_filter.mp t).2⟩
  apply (card_le_card c).trans
  rw [card_sdiff_of_subset (show V ⊆ G q ∩ Y from filter_subset _ _)]
  have := low (π q)
  have hi := high q hq
  omega

theorem integer_bound (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hsync : Sync M) (st : Stable M v (2*K+2) (divisions K) J)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d)
    (scale : Scale P (Fintype.card Q) (Fintype.card Q/divisions K) N R)
    (enough : N+R ≤ K * Fintype.card Q) {x y : X} (apart : ¬ Merges M L (ι x) (ι y)) :
    let n := Fintype.card Q
    let C := n-Fintype.card X
    let E := n/divisions K
    P * (2*s) ≤ P * (C^2+(n+C)*(d+2*E)+2*n*(3*E)) + 2*n^2 := by
  let n := Fintype.card Q
  let G := graph M id t
  let Γ := graph M ι s
  let E := n/divisions K
  have hst := cal.start
  have htu := cal.last
  have hu := cal.inside
  have width := cal.width
  rw [show 2*K+2-1 = 2*K+1 by omega,Nat.add_mul,one_mul,Nat.mul_add] at width
  have fits : t+(N+R) ≤ u := by
    linarith only [width,enough,hst,Nat.zero_le (K*v.length),Nat.zero_le n,
      Nat.zero_le (K*Fintype.card Q)]
  have hit (a : X) : ι a ∈ states M v := by rw [← p.range_eq]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨H,symm,sub,count,trace⟩ := along hsync
    (show ¬ Merges M t (ι x) (ι y) from fun h => apart (h.mono (by omega))) (hit x) (hit y)
  have lift := graph_subset_whole M ι v π p.factor (s := s) (t := t) (by omega)
  have rank (w : List α) (hw : w.length ≤ K*n+n) :
      Fintype.card X ≤ (states M (v ++ w ++ v)).card + E := by
    rw [List.append_assoc]
    apply st.core_rank p
    rw [List.length_append]
    unfold n at hw
    linarith only [hw,Nat.zero_le (K*v.length),Nat.zero_le v.length,Nat.zero_le (K*Fintype.card Q),
      Nat.zero_le (Fintype.card Q)]
  have light (w : List α) (hw : w.length ≤ N+R) :
      Thin π H Γ (run M (states M v) w) E := by
    apply thin sub lift cal.low
    · have h := rank w (hw.trans (enough.trans (Nat.le_add_right _ _)))
      rw [states,run_append,run_append,← p.run_image,card_image_of_injective _ p.inj] at h
      exact h
    · exact inside p (fun z => (card_le_card (graph_mono fits)).trans (cal.high z)) w hw
  have fees := sparse p.onto symm (CernyTransport.sym M ι s) scale light trace
  have g (z : X) : (graph M ι (t+Fintype.card Q) z).card ≤ d+2*E :=
    (card_le_card (graph_mono htu)).trans (cal.high z)
  have bad (q : Q) : (exceptions π H Γ q).card ≤ 3*E := by
    have h : exceptions π H Γ q ⊆ exceptions π G Γ q := by
      intro z hz
      obtain ⟨f,i⟩ := mem_exceptions.mp hz
      exact mem_exceptions.mpr ⟨f,i.trans (sub q)⟩
    apply (card_le_card h).trans
    have e := exceptions_le M ι v π p.factor sc (s := s) (t := t) (by omega)
      (D := E) (fun w hw => rank w (hw.le.trans (Nat.le_add_left _ _))) cal.low g q
    exact e.trans (by omega)
  have high (z : X) : (Γ z).card ≤ d+2*E :=
    (card_le_card (graph_mono (by omega : s ≤ t+Fintype.card Q))).trans (g z)
  exact (Nat.mul_le_mul_left P ((Nat.mul_le_mul_left 2 (show s ≤ t by omega)).trans count)).trans
    (CernyFibreTotal.count p.onto symm (CernyTransport.sym M ι s) high bad fees)

def horizon (P : ℕ) :=
  depth P + 2 * factor P + 2 * (factor P * (factor P * (4*2^P + factor P*(4*2^P)))) +
    2 * 2^depth P + 2

theorem scale {n : ℕ} (hp : 0 < P) (hk : horizon P ≤ K) (hn : horizon P ≤ n) :
    ∃ N R, Scale P n (n/divisions K) N R ∧ N+R ≤ K*n := by
  unfold horizon at hk hn
  let E := n/divisions K
  let B := factor P * (factor P * (4*2^P + factor P*(4*2^P)))
  have e : E*K ≤ n := error_le K n
  have k : 2*B ≤ K := by unfold B; omega
  have np : 0 < n := by omega
  refine ⟨2^depth P*n+1,2^depth P+1,⟨hp,?_,?_,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,?_⟩
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left E (by omega : depth P ≤ K)).trans e
  · have le := (Nat.mul_le_mul_left E k).trans e
    have a : 2*factor P ≤ n := by omega
    change factor P * (factor P*(4*E*2^P+factor P*(4*E*2^P))+1) ≤ n
    unfold B at le
    linarith only [le,a]
  · have ne : 2 * 2^depth P + 2 ≤ K := by omega
    linarith only [Nat.mul_le_mul_right n ne,Nat.le_mul_of_pos_right (2^depth P) np,np]

private theorem normalize {m n : ℕ} (np : 0 < n) (mn : m ≤ n) (pp : 0 < P)
    (err : D*P ≤ n)
    (bound : P*(2*s) ≤ P*((n-m)^2+(n+(n-m))*(d+2*D)+2*n*(3*D)) + 2*n^2) :
    let c := (↑(n-m):ℚ)/n
    (s:ℚ)/(n:ℚ)^2 ≤ c^2/2+(1+c)*((d:ℚ)/n)/2+6/(P:ℚ) := by
  have h := Nat.cast_le (α := ℚ) |>.mpr bound
  have e : (D:ℚ)*P ≤ n := by exact_mod_cast err
  push_cast at h
  rw [Nat.cast_sub mn] at h ⊢
  dsimp only
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℚ) n),
    show 0 ≤ (P:ℚ)*m*D by positivity]

theorem time (hp : 0 < P) (pj : P ≤ J) (jk : J ≤ K) (hk : horizon P ≤ K)
    (hn : horizon P ≤ Fintype.card Q)
    (p : Core M ι π v) (sc : ∀ x y, ∃ w, M.evalFrom x w = y)
    (hsync : Sync M) (st : Stable M v (2*K+2) (divisions K) J)
    (cal : Calm M ι v (2*K+2) (divisions K) L s t u d)
    {x y : X} (apart : ¬ Merges M L (ι x) (ι y)) :
    let n := Fintype.card Q
    let c := (↑(n-Fintype.card X):ℚ)/n
    (L:ℚ)/(n:ℚ)^2 ≤ c^2/2 + (1+c)*((d:ℚ)/n)/2 + 7/(P:ℚ) := by
  let n := Fintype.card Q
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  obtain ⟨N,R,h,le⟩ := scale hp hk hn
  have b := integer_bound p sc hsync st cal h le apart
  have e := (Nat.mul_le_mul_left (n/divisions K) (pj.trans jk)).trans (error_le K n)
  have l := normalize np (Fintype.card_le_of_surjective π p.onto) hp e b
  have sl : L*P ≤ s*P+n^2 := by
    have q := (Nat.mul_le_mul_right _ pj).trans st.bounded
    have z := Nat.mul_le_mul_right P cal.close
    rw [Nat.add_mul,mul_comm _ P] at z
    unfold n
    linarith only [q,z]
  have lt : (L:ℚ)/(n:ℚ)^2 ≤ (s:ℚ)/(n:ℚ)^2 + 1/(P:ℚ) := by
    field_simp
    have q : (L:ℚ)*P ≤ s*P+(n:ℚ)^2 := by exact_mod_cast sl
    linarith only [q]
  dsimp only at l ⊢
  rw [show (7:ℚ)/P = 6/(P:ℚ) + 1/P by ring,← add_assoc]
  exact lt.trans (add_le_add l le_rfl)

end CernyFibreTime
