import UnitaryQFT.Fourier.Scale
import UnitaryQFT.Fourier.Retained
import UnitaryQFT.Quantum.ShiftCalibration

/-!
# Calibration for the ideal word couplings

We take the actual comparison unitary, including the XOR registers,
as the input to the shift correction. The bounds here assume a
controlled implementation of that correction to error δ per shift,
and an estimate of the ideal scalar to the stated precision.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {q k : ℕ}

theorem init_block {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (U : Sq (A × E)) (e : E) :
    zeroBlock (init A e) U = U.submatrix (fun y => (y,e)) (fun x => (x,e)) := by
  ext i j
  simp [zeroBlock, init, appendKet, basis, Pi.single_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

theorem comparison_contract (q k : ℕ) (even : q/2 + q/2 = q) :
    ‖comparisonBlock q k‖ ≤ 1 := by
  rw [← comparison_block q k even, ← init_block]
  exact zeroBlock_contract (init_iso _) (comparison_iso q k)

/-- Ideal scalar with its exact dependence on the comparison probability. -/
def wordScale (q k : ℕ) := (7/8:ℂ) * (1-(loss q:ℂ))^k

variable {B : Type} [Fintype B] [DecidableEq B] {J : Op (Register q k) B}
    {U : Shift (q*(2*(k+1))) → Sq B} {δ : ℝ} {m : ℕ} {t : ℂ}

theorem corrected_words (even : q/2 + q/2 = q)
    (corr : ∀ i, ‖zeroBlock J (U i) -
      correctedTerm (near q (2*(k+1))) (residual q (2*(k+1))) (comparisonBlock q k) i‖ ≤ δ) :
    ‖zeroBlock (appendWork J (uniformShifts (q*(2*(k+1))))) (multiplex U) -
      wordScale q k • qft (q*(2*(k+1)))‖ ≤ δ := by
  have he := shift_average_error corr
  rw [averaged_comparisons _ _ even, smul_smul] at he
  exact he

theorem corrected_words_diamond {D : Process B (Register q k)}
    (even : q/2 + q/2 = q) (hq : 0 < q)
    (width : 256 * Nat.clog 2 (2*(q*(2*(k+1)))) ≤ q)
    (hD : Discards J D) (hJ : IsIso J) (hu : ∀ i, IsIso (U i))
    (corr : ∀ i, ‖zeroBlock J (U i) -
      correctedTerm (near q (2*(k+1))) (residual q (2*(k+1))) (comparisonBlock q k) i‖ ≤ δ)
    (ht : ‖wordScale q k - t‖ ≤ 1 / (2:ℝ)^m) :
    let P := q*(2*(k+1))
    let K := appendWork J (uniformShifts P)
    let L := withPhaseRegister K (2^m)
    let W := calibrated K (multiplex U) (2^m) t
    let discard := (readRight (B × Shift P) (Fin (2 ^ m))).seq
      ((readRight B (Shift P)).seq D)
    Process.diamond ((Process.single (W * L)).seq discard) (fourierChannel P) ≤
      40 * Real.sqrt (δ + 1 / (2:ℝ)^m) := by
  have hz : 72/100 ≤ ‖wordScale q k‖ :=
    (ideal_word_scalar (k := k) even hq rfl width).2.2.2
  exact calibration_diamond (hD.append (shifts_len _)) (appendWork_iso hJ (shifts_len _))
    (multiplex_iso hu) (qft_iso _) (corrected_words even corr) hz ht

/-- Allow an operator-norm error ε in the ideal word block, in addition
to the error δ in the correction for each shift. -/
theorem perturbed_words (even : q/2 + q/2 = q) {A : Sq (Register q k)} {ε : ℝ}
    (he : Near A (comparisonBlock q k) ε)
    (corr : ∀ i, ‖zeroBlock J (U i) -
      correctedTerm (near q (2*(k+1))) (residual q (2*(k+1))) A i‖ ≤ δ) :
    ‖zeroBlock (appendWork J (uniformShifts (q*(2*(k+1))))) (multiplex U) -
      wordScale q k • qft (q*(2*(k+1)))‖ ≤ δ + (7/8)*ε := by
  have hc := shift_average_error corr
  rw [word_averaging _ _ even, smul_smul] at hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc ?_)
  rw [wordScale, ← sub_smul, ← mul_sub, norm_smul, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (iso_op_le (qft_iso _))).trans ?_
  norm_num
  linarith [comparison_stability even he]

end UnitaryQFT
