module

public import Cerny.Ranks

/-!
# First Time Maximum Degree Exceeds a Threshold

Choose the first time exceeding k. The merging word length up to that time is at most n².
Evaluate the extraction inequality using the rank of words of length at most 2n², including the time to read the previously chosen word v.
-/

@[expose] public section

namespace CernyArrival

open Finset CernyRanks CernyThreshold CernyReturn CernyTransport
open scoped Classical

variable {α Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
variable {M : DFA α Q} {ι : X → Q} {π : Q → X} {v g : List α} {k s : ℕ}

theorem arrival (p : Core M ι π v) (hsync : Sync M) (hv : v.length ≤ Fintype.card Q ^ 2)
    (best : Minimum M (2 * Fintype.card Q ^ 2) g)
    (small : ∀ x, (graph M ι s x).card ≤ k) (hk : k + 1 < Fintype.card X) :
    let n := Fintype.card Q
    let B := n - (states M g).card
    ∃ l, s < l ∧ l ≤ n^2 ∧ ∀ (m t : ℕ) [NeZero m],
      2 * l * m^2 * t^2 ≤ m^2 * t^2 * (B+t+3*m) * (B+t+2*m) +
        2 * l * (m^3 * B + t^2 * ((n + 2*m)*k)) := by
  let n := Fintype.card Q
  let P (j : ℕ) := ∃ x, k < (graph M ι j x).card
  let x := π M.start
  have all : graph M ι (n^2) x = univ.erase x := by
    ext y
    simp only [mem_graph, mem_erase, mem_univ, and_true]
    exact ⟨And.left, fun h => ⟨h, pair_time M hsync _ _⟩⟩
  have hit : P (n^2) :=
    ⟨x, by rw [all, card_erase_of_mem (mem_univ _), card_univ]; omega⟩
  have ex : ∃ j, P j := ⟨_, hit⟩
  let l := Nat.find ex
  have last : l ≤ n^2 := Nat.find_min' ex hit
  obtain ⟨y, hy⟩ := Nat.find_spec ex
  have first : s < l := by
    by_contra! le
    exact hy.not_ge ((card_le_card (graph_mono le)).trans (small y))
  refine ⟨l, first, last, fun m t _ => ?_⟩
  apply first_degree (M := M) (X := states M v) m t
  · intro q hq
    rw [← p.range_eq] at hq
    obtain ⟨z, _, rfl⟩ := mem_image.mp hq
    rw [p.neighbors]
    exact not_lt.mp (fun h => Nat.find_min ex (show l-1 < l by omega) ⟨z,h⟩)
  · refine ⟨ι y, ?_, ?_⟩
    · rw [← p.range_eq]
      exact mem_image_of_mem _ (mem_univ _)
    · rwa [p.neighbors]
  · intro w hw
    rw [card_compl, states_append]
    apply Nat.sub_le_sub_left
    apply best.low
    rw [List.length_append]
    change _ ≤ 2 * n^2
    change v.length ≤ n^2 at hv
    omega

end CernyArrival
