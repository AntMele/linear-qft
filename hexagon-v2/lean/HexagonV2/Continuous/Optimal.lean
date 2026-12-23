import HexagonV2.Continuous.Bounds

/-!
# Optimality with arbitrary single-qubit and two-qubit unitaries

The gate lists are selected before the precision-to-width bound K.
The constant D depends on K, while both lower bounds hold uniformly
for every error less than one.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

/-- Linear two-qubit count and logarithmic depth for both targets,
with arbitrary zero-initialized auxiliary registers in the minima. -/
theorem continuous_optimal :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      ∀ K : ℝ, 0 ≤ K → ∃ D : ℝ, 0 < D ∧
        ∀ n : ℕ, 50 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → Real.logb 2 (1/ε) ≤ K*n →
          Continuous.Bounds (f n (precision ε)).1 (plainWires n) (qft n) n D ε ∧
          Continuous.Bounds (f n (precision ε)).2
            (controlledWires n) (ctrl (qft n)) n D ε := by
  obtain ⟨C,f,hC,hf,h⟩ := optimal_qft
  refine ⟨C,f,hC,hf,fun K hK => ⟨Continuous.factor C K,Continuous.factor_pos hC hK,?_⟩⟩
  intro n hn ε hp he hk
  obtain ⟨h₁,h₂⟩ := h n (by omega) ε hp he
  exact ⟨Continuous.from_discrete (Target.plain n) hn hp he hK hk h₁,
    Continuous.from_discrete (Target.controlled n) hn hp he hK hk h₂⟩

end HexagonV2
