import UnitaryQFT.Product.BaseDecompose

/-! Specialize the regular multigraph decomposition to the adjacency
relation of a simple bipartite graph. -/
namespace UnitaryQFT.Product.Cyclic.Base
open Finset

theorem matching_sums {I : Type} [Fintype I] [DecidableEq I] {h : ℕ}
    (R : I → I → Prop) [DecidableRel R]
    (row : ∀ i, (univ.filter (R i)).card = h)
    (col : ∀ j, (univ.filter (fun i => R i j)).card = h) :
    ∃ σ : Fin h → Equiv.Perm I, ∀ (x : I → ℝ) (i : I),
      ∑ j, x (σ j i) = ∑ j ∈ univ.filter (R i), x j := by
  let A (i j : I) := if R i j then (1:ℕ) else 0
  have hr (i : I) : ∑ j, A i j = h := by simpa [A,← card_filter] using row i
  have hc (j : I) : ∑ i, A i j = h := by simpa [A,← card_filter] using col j
  obtain ⟨σ,hσ⟩ := decompose A hr hc
  refine ⟨σ,fun x i => ?_⟩
  calc
    _ = ∑ j, (A i j : ℝ) * x j := by
      simp only [hσ,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul,ite_mul,
        zero_mul,one_mul]
      rw [sum_comm]
      simp
    _ = _ := by simp [A, sum_filter,ite_mul]

end UnitaryQFT.Product.Cyclic.Base
