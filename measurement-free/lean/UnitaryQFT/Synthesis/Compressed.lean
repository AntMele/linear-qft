import UnitaryQFT.Decoder.VoteBudget
import UnitaryQFT.Synthesis.PhysicalErase

/-! The proof uses the estimates for the individual voting scales
before summation. The same constant works for every input size. -/
noncomputable section
namespace UnitaryQFT
open LinearQFT Voting Readout
open scoped Classical

/-- Appendix F. The two passes on a group must be implemented with
the per-scale budgets, including reconstruction and data movement. -/
def CompressedPasses (a : ℕ) :=
  ∀ t : ℕ, 1 ≤ t →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (P : Partitions I) (m : Mate I) (F : P.Passes t),
      Fintype.card I = 2^(128*(t*(t+1))) ∧ P.Separated m t ∧
      (∀ c i, (P.bucket 1 c i).card = 256) ∧ F.LocalBound a

variable {a b g : ℕ}

theorem compressed_groups (h : CompressedPasses a) : ∃ c, LinearGroups c := by
  obtain ⟨C,hC⟩ := Partitions.Passes.total
  refine ⟨C*a+415,?_⟩
  intro k t ht hk hkt
  obtain ⟨I,fi,di,P,m,F,hi,sep,hb,hf⟩ := h t ht
  refine ⟨I,Location × P.Rows,fi,di,_,_,hi,?_,F.protectedChecks sep hk hkt,
    F.sparse sep hk hkt hb,hC F sep hk hkt hb a hf⟩
  have hc : Fintype.card Location = 9 := by simp [Location]
  rw [Fintype.card_prod,hc]
  exact P.row_count hb

theorem circuit_bounds_of_passes
    (h : ∀ n l : ℕ, b*(l+1) ≤ n → 1 ≤ n → Nonempty (Product.Trial n l (g*n)))
    (f : CompressedPasses a) : CircuitBounds := by
  obtain ⟨c,hc⟩ := compressed_groups f
  exact circuit_bounds_of_trials h hc

end UnitaryQFT
