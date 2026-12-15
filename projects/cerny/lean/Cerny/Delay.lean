module

public import Cerny.SparseCore

/-!
# A Binary Automaton Requiring Quadratic Length for Constant-Fraction Compression

Take regular states 0,…,m−1 and path states m,…,m+k−1. Letter a advances one step
along the path and wraps from the end back to m−1; letter b cycles 0,…,m and sends
all path states to 0.
-/

@[expose] public section

namespace CernyDelay

open Finset CernyRanks CernyReturn

inductive Letter | a | b deriving DecidableEq
open Letter

variable (m k : ℕ) [NeZero m] [NeZero k]

abbrev State (m k : ℕ) := Fin (m+k)

def step (x : State m k) (c : Letter) : State m k := by
  have hm := NeZero.pos m
  have hk := NeZero.pos k
  exact match c with
  | a => if x.val < m then x else
      if h : x.val+1 < m+k then ⟨x.val+1,h⟩ else ⟨m-1,by omega⟩
  | b => if h : x.val < m then ⟨x.val+1,by omega⟩ else ⟨0,by omega⟩

def machine : DFA Letter (State m k) where
  step := step m k
  start := ⟨0,by have := NeZero.pos m; omega⟩
  accept := ∅

theorem a_val (x : State m k) : ((machine m k).step x a).val =
    if x.val < m then x.val else if x.val+1 < m+k then x.val+1 else m-1 := by
  simp only [machine,step]
  split_ifs <;> rfl

theorem b_val (x : State m k) : ((machine m k).step x b).val =
    if x.val < m then x.val+1 else 0 := by
  simp only [machine,step]
  split_ifs <;> rfl

/-- If h = 0 then no path state is present; if h > 0 then m+h−1 is the only allowed path state. -/
def Clean (S : Finset (State m k)) (h : ℕ) :=
  h ≤ k ∧ ∀ x ∈ S, x.val < m ∨ x.val+1 = m+h

def first (i : Fin (m+1)) : State m k :=
  ⟨i.val,by have := NeZero.pos k; omega⟩

def base : Finset (State m k) := univ.image (first m k)

omit [NeZero m] in
theorem base_size : (base m k).card = m+1 := by
  have inj : Function.Injective (first m k) := fun _ _ e => Fin.ext (congrArg (fun z : State m k => z.val) e)
  rw [base,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

omit [NeZero m] in
theorem base_clean : Clean m k (base m k) 1 := by
  refine ⟨NeZero.pos k,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  simp only [first]
  omega

variable {m k} {h : ℕ} {S : Finset (State m k)}

/-- Charge increases in h as well; h resets from k to 0 only when a state is lost. -/
theorem next (ok : Clean m k S h) (c : Letter) :
    ∃ u, Clean m k (run (machine m k) S [c]) u ∧
      S.card*(k+1)+u ≤ (run (machine m k) S [c]).card*(k+1)+1+h := by
  obtain ⟨hk,range⟩ := ok
  cases c with
  | b =>
    have inj : Set.InjOn (fun x => (machine m k).evalFrom x [b]) ↑S := by
      intro x hx y hy e
      have := congrArg Fin.val e
      simp only [DFA.evalFrom_singleton,b_val] at this
      have ax := range x hx
      have ay := range y hy
      apply Fin.ext
      split_ifs at this <;> omega
    refine ⟨1,⟨NeZero.pos k,?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      rw [DFA.evalFrom_singleton,b_val]
      split <;> omega
    · rw [run,card_image_iff.mpr inj]
      omega
  | a =>
    by_cases top : h = k
    · let endpt : State m k := ⟨m+k-1,by have := NeZero.pos m; omega⟩
      have sub : S ⊆ insert endpt (run (machine m k) S [a]) := by
        intro x hx
        rcases range x hx with lo | hi
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨x,hx,by
            apply Fin.ext
            rw [DFA.evalFrom_singleton,a_val,ite_eq_left lo]⟩))
        · exact mem_insert.mpr (Or.inl (Fin.ext (by simp only [endpt]; omega)))
      refine ⟨0,⟨by omega,?_⟩,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have := range y hy
        have := NeZero.pos m
        rw [DFA.evalFrom_singleton,a_val]
        split_ifs <;> omega
      · have l := (card_le_card sub).trans (card_insert_le _ _)
        linarith only [top,Nat.mul_le_mul_right (k+1) l]
    · have inj : Set.InjOn (fun x => (machine m k).evalFrom x [a]) ↑S := by
        intro x hx y hy e
        have := congrArg Fin.val e
        simp only [DFA.evalFrom_singleton,a_val] at this
        have ax := range x hx
        have ay := range y hy
        apply Fin.ext
        split_ifs at this <;> omega
      refine ⟨h+1,⟨by omega,?_⟩,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have := range y hy
        rw [DFA.evalFrom_singleton,a_val]
        split_ifs <;> omega
      · rw [run,card_image_iff.mpr inj]
        omega

theorem account (ok : Clean m k S h) (w : List Letter) :
    ∃ u, Clean m k (run (machine m k) S w) u ∧
      S.card*(k+1)+u ≤ (run (machine m k) S w).card*(k+1)+w.length+h := by
  induction w generalizing S h with
  | nil => exact ⟨h,by simpa [run],by simp [run]⟩
  | cons c w ih =>
    obtain ⟨h',safe,fee⟩ := next ok c
    obtain ⟨u,last,cost⟩ := ih safe
    rw [show c::w = [c]++w from rfl,run_append,List.length_append,List.length_singleton]
    exact ⟨u,last,by omega⟩

variable (m k)

/-- Lower bound on the shortest length to reach target rank r, applicable also to the empty word. -/
theorem lower (w : List Letter) :
    (m+1)*(k+1) ≤ (states (machine m k) w).card*(k+1)+w.length+1 := by
  obtain ⟨u,_,cost⟩ := account (base_clean m k) w
  rw [base_size] at cost
  have sub : run (machine m k) (base m k) w ⊆ states (machine m k) w :=
    image_mono _ (subset_univ _)
  have := Nat.mul_le_mul_right (k+1) (card_le_card sub)
  omega

theorem walk (t : ℕ) (x : State m k) :
    ((machine m k).evalFrom x (List.replicate t a)).val =
      if x.val < m then x.val else if x.val+t < m+k then x.val+t else m-1 := by
  have hm := NeZero.pos m
  induction t generalizing x with
  | zero =>
    simp only [List.replicate_zero,DFA.evalFrom_nil]
    split_ifs <;> omega
  | succ t ih =>
    rw [List.replicate_succ,DFA.evalFrom_cons,ih,a_val]
    split_ifs <;> omega

theorem wait_all (x : State m k) :
    ((machine m k).evalFrom x (List.replicate k a)).val = min x.val (m-1) := by
  rw [walk]
  split_ifs <;> omega

def word (k : ℕ) : ℕ → List Letter
  | 0 => List.replicate k a
  | h+1 => word k h ++ b :: List.replicate k a

omit [NeZero k] in
theorem word_length (h : ℕ) : (word k h).length+1 = (h+1)*(k+1) := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    simp only [word,List.length_append,List.length_cons,List.length_replicate]
    linarith only [ih]

theorem word_eval (h : ℕ) (x : State m k) :
    ((machine m k).evalFrom x (word k h)).val = min (x.val+h) (m-1) := by
  have hm := NeZero.pos m
  induction h with
  | zero => simpa [word] using wait_all m k x
  | succ h ih =>
    rw [word,DFA.evalFrom_of_append,DFA.evalFrom_cons,wait_all,b_val,ih]
    split <;> omega

theorem word_rank (h : ℕ) (small : h < m) : (states (machine m k) (word k h)).card = m-h := by
  let S := states (machine m k) (word k h)
  have sub : S.image Fin.val ⊆ Ico h m := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [mem_Ico,word_eval]
    omega
  have hi := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hi
  apply le_antisymm hi
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
  have e := lower m k (word k h)
  rw [add_assoc,word_length] at e
  rw [Nat.sub_mul]
  linarith only [e,show h*(k+1) ≤ m*(k+1) from Nat.mul_le_mul_right _ small.le,
    Nat.sub_add_cancel (Nat.mul_le_mul_right (k+1) small.le)]

/-- Exact shortest-length formula holding simultaneously for all target ranks 1 ≤ r ≤ m. -/
theorem exact_rank (r : ℕ) (hr : 0 < r) (le : r ≤ m) :
    ∃ w, (states (machine m k) w).card = r ∧ w.length+1 = (m+1-r)*(k+1) ∧
      ∀ u, (states (machine m k) u).card ≤ r → w.length ≤ u.length := by
  have len : (word k (m-r)).length+1 = (m+1-r)*(k+1) := by
    rw [word_length,show m-r+1 = m+1-r by omega]
  refine ⟨word k (m-r),by rw [word_rank m k (m-r) (by omega)]; omega,len,?_⟩
  intro u size
  have e := lower m k u
  have f := Nat.mul_le_mul_right (k+1) size
  have g := congrArg (fun t => t*(k+1)) (show m+1-r+r = m+1 by omega)
  simp only [Nat.add_mul] at g
  linarith only [e,f,g,len]

theorem reset (x : State m k) :
    ((machine m k).evalFrom x (word k (m-1))).val = m-1 := by
  rw [word_eval]
  omega

theorem sync : Sync (machine m k) := by
  refine ⟨word k (m-1),⟨m-1,by have := NeZero.pos m; omega⟩,fun x => Fin.ext ?_⟩
  exact reset m k x

theorem rotate (x : State m k) (z : x.val = 0) (t : ℕ) (ht : t ≤ m) :
    ((machine m k).evalFrom x (List.replicate t b)).val = t := by
  induction t with
  | zero => simpa using z
  | succ t ih =>
    rw [List.replicate_succ',DFA.evalFrom_append_singleton,b_val,ih (by omega)]
    split <;> omega

theorem strong (x y : State m k) : ∃ w, (machine m k).evalFrom x w = y := by
  have hm := NeZero.pos m
  let p := word k (m-1) ++ [b,b]
  have zero : ((machine m k).evalFrom x p).val = 0 := by
    simp only [p,DFA.evalFrom_of_append,DFA.evalFrom_cons,DFA.evalFrom_nil,b_val,reset]
    split_ifs <;> omega
  by_cases lo : y.val ≤ m
  · refine ⟨p ++ List.replicate y.val b,Fin.ext ?_⟩
    rw [DFA.evalFrom_of_append,rotate m k _ zero _ lo]
  · refine ⟨p ++ List.replicate m b ++ List.replicate (y.val-m) a,Fin.ext ?_⟩
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,walk,rotate m k _ zero m le_rfl]
    split_ifs <;> omega

/-- Since b sends all path states to 0, its image always lies in the first m+1 states. -/
theorem b_inside (x : State m k) : ((machine m k).evalFrom x [b]).val ≤ m := by
  rw [DFA.evalFrom_singleton,b_val]
  split <;> omega

theorem b_image : states (machine m k) [b] = base m k := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨⟨_,Nat.lt_succ_of_le (b_inside m k x)⟩,mem_univ _,rfl⟩
  · have inj : Set.InjOn (fun x => (machine m k).evalFrom x [b]) ↑(base m k) := by
      intro x hx y hy e
      have ax := (base_clean m k).2 x hx
      have ay := (base_clean m k).2 y hy
      have val := congrArg Fin.val e
      simp only [DFA.evalFrom_singleton,b_val] at val
      apply Fin.ext
      split_ifs at val <;> omega
    have sub : run (machine m k) (base m k) [b] ⊆ states (machine m k) [b] :=
      image_mono _ (subset_univ _)
    have le := card_le_card sub
    rwa [run,card_image_iff.mpr inj] at le

theorem minimum_b (long : 2 ≤ k) : Minimum (machine m k) 1 [b] := by
  refine ⟨by simp,?_⟩
  intro w len
  rw [b_image,base_size]
  by_contra! lt
  have le := Nat.mul_le_mul_right (k+1) (Nat.le_of_lt_succ lt)
  linarith only [le,lower m k w,len,long]

/-- Regular states carry their own index as label, while all path states share the label m. -/
def label (x : State m k) := min m x.val

theorem advance (x : State m k) (w : List Letter) :
    ((machine m k).evalFrom x w).val ≤ x.val+w.length := by
  induction w generalizing x with
  | nil => simp
  | cons c w ih =>
    rw [DFA.evalFrom_cons,List.length_cons]
    have e := ih ((machine m k).step x c)
    cases c
    · rw [a_val] at e
      split_ifs at e <;> omega
    · rw [b_val] at e
      split_ifs at e <;> omega

/-- Before the end of the path can be passed, two states cannot acquire equal labels for the first time. -/
theorem labels (w : List Letter) (x y : State m k)
    (lx : x.val+w.length < m+k) (ly : y.val+w.length < m+k)
    (eq : label m k ((machine m k).evalFrom x w) = label m k ((machine m k).evalFrom y w)) :
    label m k x = label m k y := by
  induction w generalizing x y with
  | nil => exact eq
  | cons c w ih =>
    rw [List.length_cons] at lx ly
    rw [DFA.evalFrom_cons,DFA.evalFrom_cons] at eq
    have ax := advance m k x [c]
    have ay := advance m k y [c]
    rw [List.length_singleton,DFA.evalFrom_singleton] at ax ay
    have h := ih _ _ (by omega) (by omega) eq
    unfold label at h ⊢
    cases c
    · rw [a_val,a_val] at h
      split_ifs at h <;> omega
    · rw [b_val,b_val] at h
      split_ifs at h <;> omega

open CernySparseCore

abbrev X := ↥(states (machine m k) [b])

theorem initial (x : X m k) : x.val.val ≤ m := by
  obtain ⟨q,_,eq⟩ := mem_image.mp x.property
  rw [← eq]
  exact b_inside m k q

/-- Each image contains at most one path state. Laying out more intervals than images in W
    leaves a gap of length K along the path. -/
theorem gap {K : ℕ} (W : Finset (List Letter)) (small : W.card ≤ K) :
    ∃ i ≤ K, ∀ w ∈ W, ∀ x : X m k,
      ((machine m k).evalFrom x.val w).val ≤ m+(i+1)*K →
      ((machine m k).evalFrom x.val w).val ≤ m+i*K := by
  classical
  have ex (w : List Letter) : ∃ h, Clean m k (run (machine m k) (base m k) w) h :=
    (account (base_clean m k) w).imp fun _ p => p.1
  choose h clean using ex
  by_contra! no
  have hit (i : Fin (K+1)) : ∃ w ∈ W, i.val*K+1 < h w ∧ h w ≤ (i.val+1)*K+1 := by
    obtain ⟨w,hw,x,up,lo⟩ := no i.val (Nat.le_of_lt_succ i.isLt)
    have hx : x.val ∈ base m k := by rw [← b_image]; exact x.property
    have c := (clean w).2 _ (mem_image_of_mem _ hx)
    change ((machine m k).evalFrom x.val w).val < m ∨
      ((machine m k).evalFrom x.val w).val+1 = m+h w at c
    exact ⟨w,hw,by omega,by omega⟩
  choose f mem low high using hit
  have sep (i j : Fin (K+1)) (lt : i < j) (e : f i = f j) : False := by
    have hi := high i
    rw [e] at hi
    have le := Nat.mul_le_mul_right K (show i.val+1 ≤ j.val from lt)
    have lo := low j
    omega
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (sep _ _ lt e).elim
    · rfl
    · exact (sep _ _ gt e.symm).elim
  have sub : univ.image f ⊆ W := image_subset_iff.mpr fun i _ => mem i
  have lt := (card_le_card sub).trans small
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at lt
  omega

theorem no_route {K : ℕ} (W : Finset (List Letter)) (small : W.card ≤ K)
    (long : (K+1)*K < k) (p q : X m k)
    (r : Route (machine m k) K (Together (machine m k) (Subtype.val : X m k → State m k) W)
      p.val q.val) : p = q := by
  obtain ⟨i,hi,miss⟩ := gap m k W small
  have bound := Nat.mul_le_mul_right K (Nat.succ_le_succ hi)
  change (i+1)*K ≤ (K+1)*K at bound
  have eq (x y : State m k)
      (path : Route (machine m k) K (Together (machine m k)
        (Subtype.val : X m k → State m k) W) x y)
      (lx : x.val ≤ m+(i+1)*K) (ly : y.val ≤ m+(i+1)*K) :
      label m k x = label m k y := by
    induction path with
    | done => rfl
    | step x y w short inside _ ih =>
      obtain ⟨u,hu,z,v,rfl,rfl⟩ := inside
      have ax := miss u hu z lx
      have ay := miss u hu v ly
      have bx := advance m k ((machine m k).evalFrom z.val u) w
      have by' := advance m k ((machine m k).evalFrom v.val u) w
      rw [Nat.succ_mul] at bound
      apply labels m k w _ _ (by omega) (by omega)
      apply ih <;> rw [Nat.succ_mul] <;> omega
  have px := initial m k p
  have qx := initial m k q
  have e := eq _ _ r (by omega) (by omega)
  unfold label at e
  exact Subtype.ext (Fin.ext (by omega))

theorem no_few_images (K t : ℕ) (long : (K+1)*K < k) :
    ¬ FewImages (machine m k) (Subtype.val : X m k → State m k) t K := by
  rintro ⟨x,Y,many,paths⟩
  have sub : Y ⊆ {x} := by
    intro y hy
    obtain ⟨W,size,_,route⟩ := paths y hy
    exact mem_singleton.mpr (no_route m k W size long x y route).symm
  have sy := card_le_card sub
  rw [card_singleton] at sy
  rw [Fintype.card_fin] at many
  have e := many.trans (Nat.mul_le_mul_left K sy)
  have hh : K ≤ (K+1)*K := Nat.le_mul_of_pos_left K (Nat.succ_pos K)
  omega


/-- Given n and r, choose the two factors as nearly equal as possible. -/
theorem balanced (n r : ℕ) (pos : 0 < r) (room : r+2 ≤ n) :
    ∃ (m k : ℕ) (_ : NeZero m) (_ : NeZero k), m+k = n ∧ r ≤ m ∧
      ∃ w, (states (machine m k) w).card = r ∧
        w.length+1 = (n-r+2)^2/4 ∧
        ∀ u, (states (machine m k) u).card ≤ r → w.length ≤ u.length := by
  let k := (n-r)/2
  let m := n-k
  have hp : 0 < k := by unfold k; omega
  have lr : r ≤ m := by unfold m k; omega
  let _ : NeZero k := ⟨hp.ne'⟩
  let _ : NeZero m := ⟨(pos.trans_le lr).ne'⟩
  obtain ⟨w,rank,len,optimal⟩ := exact_rank m k r pos lr
  have sum : m+k = n := by unfold m k; omega
  refine ⟨m,k,inferInstance,inferInstance,sum,lr,w,rank,?_,optimal⟩
  rw [len]
  have cases : n-r = 2*k ∨ n-r = 2*k+1 := by unfold k; omega
  rcases cases with e | e
  · rw [e,show m+1-r = k+1 by omega,show (2*k+2)^2 = (k+1)*(k+1)*4 by ring]
    omega
  · rw [e,show m+1-r = k+2 by omega,show (2*k+1+2)^2 = (k+2)*(k+1)*4+1 by ring]
    omega

open CernyRankWindows CernyRankClock

/-- When m = k, the rank changes by at most a constant from time 1 up to K times linear time. -/
theorem stable_one (s K : ℕ) [NeZero s] (large : 4*(K+2)^2 ≤ s) :
    Stable (machine s s) 1 K := by
  let M := machine s s
  let L := (K+2)*(s+s+1)
  let w := (minimum M L).choose
  have hw : w.length ≤ L := (minimum M L).choose_spec.short
  have cost := lower s s w
  have loss : s+1 ≤ (states M w).card+2*(K+2) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s+1)
    change (s+1)*(s+1) ≤ (states M w).card*(s+1)+w.length+1 at cost
    unfold L at hw
    linarith only [hw,cost,Nat.zero_le K]
  have before : s+s ≤ (s+1)+deficit M 1 := by
    have h := deficit_spec (M := machine s s) (t := 1) [b] (by simp)
    rw [Fintype.card_fin,b_image,base_size] at h
    exact h
  have after : deficit M L ≤ s+s-(states M w).card := by
    unfold deficit
    rw [Fintype.card_fin]
  have le : deficit M L - deficit M 1 ≤ 2*(K+2) := by omega
  unfold Stable
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left K le).trans (by linarith only [large,Nat.zero_le K])

/-- Strong connectivity and synchronizability do not imply passage through a bounded number of images. -/
theorem unbounded_routes :
    ¬ BoundedRoutes (fun _ _ _ M => ∀ x y, ∃ u, M.evalFrom x u = y :
      ∀ (α Q : Type) [Fintype Q], DFA α Q → Prop) := by
  intro h
  obtain ⟨K,N,pos,test⟩ := h 2 (by decide)
  let s := N+4*(K+2)^2
  have large : 4*(K+2)^2 ≤ s := Nat.le_add_left _ _
  have hp : 2 ≤ s := by linarith only [large,Nat.zero_le K,Nat.zero_le (K^2)]
  have nk : N ≤ s := Nat.le_add_right _ _
  let _ : NeZero s := ⟨by omega⟩
  have long : (K+1)*K < s := by linarith only [large,Nat.zero_le K,Nat.zero_le (K^2)]
  apply no_few_images s s K 1 long
  apply test (machine s s) (strong s s) (sync s s) _ 1 [b] (minimum_b s s hp)
  · rw [Fintype.card_fin,b_image,base_size]
    omega
  · rw [Fintype.card_fin]
    have le : K ≤ s := by linarith only [large,Nat.zero_le (K^2)]
    linarith only [Nat.mul_le_mul_right (s+s+1) le,
      Nat.le_self_pow (by decide : 2 ≠ 0) s,Nat.zero_le s]
  · exact stable_one s K large
  · rw [Fintype.card_fin]
    omega

end CernyDelay
