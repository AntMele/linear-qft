import UnitaryQFT.Shifts.Retained
import UnitaryQFT.Phases.Construction
import UnitaryQFT.Synthesis.Approx

/-!
Cost and error of one retained phase layer. We use the finite circuit
for the batch as an input. The calibration scalar is kept in the target,
including when the circuit for the batch itself is approximate.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {q r g : ℕ} {δ : ℝ} {c : ℂ}

theorem phasePair_approx (even : q/2 + q/2 = q)
    (hu : ApproxBlock (c • products q r) g δ) :
    ApproxBlock (c • phasePair (near q r)) (g + 12 * (q*r)) δ := by
  obtain ⟨U,hu,he⟩ := hu
  exact ⟨_, local_compiles hu, (local_error even U c).trans he⟩

theorem phasePair_approx_one (even : q/2 + q/2 = q) (hu : ApproxBlock (products q r) g δ) :
    ApproxBlock (phasePair (near q r)) (g + 12 * (q*r)) δ := by
  simpa only [one_smul] using phasePair_approx (c := 1) even
    (by simpa only [one_smul] using hu : ApproxBlock ((1:ℂ) • products q r) g δ)

variable {α : ℝ}

theorem local_exponent (hα : 0 ≤ α) (q r : ℕ) :
    ⌊(2*α) * (q*r : ℕ)⌋₊ ≤ (2*q)*(Batch.cutoff α r + 1) := by
  have he : α * r ≤ (Batch.cutoff α r : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have h := (Nat.floor_le (by positivity : 0 ≤ (2*α) * (q*r : ℕ))).trans
    (show (2*α) * (q*r : ℕ) ≤ ((2*q : ℕ):ℝ) * ((Batch.cutoff α r : ℝ) + 1) by
      push_cast
      rw [show 2*α*(q*r:ℝ) = 2*q*(α*r) by ring]
      exact mul_le_mul_of_nonneg_left he (by positivity))
  exact_mod_cast h

variable {R K Ω : Type} [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
  [Fintype Ω] [Nonempty Ω] {C : ℕ}
  {G H : Matrix (Batch.Groups R) (Fin r) ℤ} {E : Matrix K (Batch.Groups R) ℤ}

/-- Specialize the product-phase estimate to the actual arguments of
the Fourier layer. The supplied circuit error δ is added only once. -/
theorem retained_batch (even : q/2 + q/2 = q) (hq : 0 < q)
    (hα : 0 ≤ α) (hsize : (C:ℝ) ≤ (2*q : ℕ) * α)
    (hc : Batch.Codes α C G H E)
    (M : Ω → Matrix (Batch.Groups R) (Batch.Groups R) ℤ)
    (rows : Finset (Batch.Groups R) → Finset (Batch.Groups R))
    (hr : ∀ S, ∀ i ∈ rows S, i.2.1 = true)
    (f : Batch.Pair (2*q) → ℂ) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    (hδ : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*(2*q)))
    (hu : ApproxBlock (Batch.batch (Batch.cutoff α r) G H M E rows (Batch.localGate f)) g δ) :
    ApproxBlock (((3/4:ℂ) * Batch.coefficient f 0 ^
      Fintype.card (Fin r ⊕ Batch.Groups R)) • phasePair (near q r))
      (g + 12 * (q*r)) (δ + 1 / 2^⌊(2*α) * (q*r : ℕ)⌋₊) := by
  apply phasePair_approx even
  have he := hc.error M rows hr (B := 2*q) (by omega) hsize le_rfl f hzero hf hδ
  simp only [Fintype.card_fin] at he
  obtain ⟨U,hu,hu'⟩ := hu
  refine ⟨U,hu,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hu' (he.trans ?_))⟩
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (local_exponent hα _ _))

end UnitaryQFT.Shifts
