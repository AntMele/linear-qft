import LinearQFT.Expanders.Family
import LinearQFT.Scaling.Optimal

/-!
The degree, expansion and existence proof alone suffice for the
quantum bounds. Proving classical uniformity also requires efficient
access to the graph.
-/

noncomputable section
namespace LinearQFT
open Filter Polynomial Decoder

theorem quantum_unconditional (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ G A R P : ℕ, ∀ᶠ n in atTop,
      QuantumConclusion n (p.eval (n:ℝ))⁻¹ (G*n) (A*bits n^2) (R*n) (P*bits n) := by
  obtain ⟨E⟩ := Expanders.lossless
  exact quantum_inverse_polynomial E p hd hl

/-- All sufficiently sparse transition layers are recovered by the same
deterministic modular decoder. The sequence, graph and constants are
chosen before p and the input z. -/
theorem recovery_unconditional :
    ∃ A : Family, A.d = 1024 ∧ A.ratio = 4 ∧
      ∀ i p : ℕ, ∀ z : Fin (4*A.size i) → Word p,
        (∀ k : Fin p, ((Resource.layer z k).card:ℝ) ≤ A.tau * (4*A.size i:ℕ)) →
        (A.code i).dec ((A.code i).graph.sums z) = z := by
  obtain ⟨K⟩ := Expanders.seed_exists
  exact ⟨K.family,rfl,rfl,fun _ _ _ hz => Code.recover _ hz⟩

end LinearQFT
