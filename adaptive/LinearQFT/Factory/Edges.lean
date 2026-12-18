import LinearQFT.Decoder.Family

/-!
The control list is generated column by column. Each edge occurs exactly
once. It implements all row sums in one pass over the stored adjacencies.
-/

namespace LinearQFT.Decoder.Graph
open Finset

abbrev Edge (m h : ℕ) := Fin m × Fin h

variable {m h d : ℕ}

def interactions (G : Graph m h) : List (Edge m h) :=
  (List.finRange m).flatMap fun i => ((G.col i).sort (· ≤ ·)).map (fun j => (i,j))

theorem interaction_count {G : Graph m h} (hr : G.Regular d) :
    G.interactions.length = d*m := by
  rw [interactions, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange m),
    List.toFinset_finRange]
  simp [hr _, mul_comm]

theorem sum_interactions {R : Type} [AddCommMonoid R] (G : Graph m h)
    (f : Edge m h → R) :
    (G.interactions.map f).sum = ∑ i, ∑ j ∈ G.col i, f (i,j) := by
  rw [interactions, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.map_map, ← List.sum_toFinset _ (sort_nodup _ _),
    sort_toFinset]

theorem sum_at {R : Type} [AddCommMonoid R] (G : Graph m h)
    (z : Fin m → R) (j : Fin h) :
    (G.interactions.map (fun e => if e.2 = j then z e.1 else 0)).sum =
      ∑ i ∈ G.row j, z i := by
  rw [sum_interactions, row, sum_filter]
  simp [sum_ite_eq']

end LinearQFT.Decoder.Graph
