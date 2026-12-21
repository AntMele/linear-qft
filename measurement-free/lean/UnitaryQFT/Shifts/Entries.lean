import UnitaryQFT.Shifts.Layer

/-!
Entries of the coherent shift circuit before the Taylor correction.
These formulas concern the zero block with shifts prepared from zero.
The appearance of a Fourier matrix in the last formula requires the
full phase. Truncating that phase calls for the residual correction.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT Matrix Finset

variable {P : ℕ} {B : Type} [Fintype B] [DecidableEq B]

theorem coherent_local_average (Φ : Angle P) (U : Sq (Word P × B)) (z : B) :
    zeroBlock (init (Word P × B) ((0,0) : Shift P) * init (Word P) z)
      (coherent (Taylor.sandwich Φ U)) =
      shiftAverage Φ (fun _ _ => 0) (zeroBlock (init (Word P) z) U) := by
  rw [coherent_sandwich_block]
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, uniformShifts, pairKet,
    plus, norm_mul, mul_pow, norm_sc_sq, Fintype.sum_prod_type, Taylor.localPart,
    Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, shiftAverage, correctedPhase,
    Matrix.of_apply, add_zero, sub_zero, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
  change _ = turn (Φ x t - Φ a (y-t)) * _ * _
  rw [sub_eq_add_neg (Φ x t), turn_add, show (Equiv.subRight t) y = y-t from rfl,
    show (Equiv.addRight a) x = x+a from rfl]
  push_cast
  ring

/-- Without phases every entry of the compressed matrix is the mean
of all entries of the core's zero block. -/
theorem coherent_shifted_entry (U : Sq (Word P × B)) (z : B) (y x : Word P) :
    zeroBlock (init (Word P × B) ((0,0) : Shift P) * init (Word P) z)
      (coherent (shifted U)) y x =
      (∑ u, ∑ v, U (v,z) (u,z)) / ((2:ℂ)^P)^2 := by
  rw [← sandwich_zero, coherent_local_average, shiftAverage, Matrix.of_apply]
  simpa only [correctedPhase, add_zero, sub_zero, turn_zero, one_mul, Taylor.init_entry]
    using congrArg (fun c : ℂ => c / ((2:ℂ)^P)^2)
      (sum_shifts (fun u v => U (v,z) (u,z)) x y)

/-- With the full phases the same circuit implements the trace identity
without a Taylor correction. This is a semantic equality only. -/
theorem coherent_full_phase (Φ : Angle P) (h : ∀ x y, turn (Φ x y) = χ (x*y))
    (U : Sq (Word P × B)) (z : B) :
    zeroBlock (init (Word P × B) ((0,0) : Shift P) * init (Word P) z)
      (coherent (Taylor.sandwich Φ U)) =
      (((qft P)ᴴ * zeroBlock (init (Word P) z) U).trace / (2:ℂ)^P) • qft P := by
  have he : retainedMatrix Φ = qft P := by
    ext y x
    rw [retainedMatrix, of_apply, h, qft_apply]
  rw [coherent_local_average, averaging _ _ (by simpa using h), he]

end UnitaryQFT.Shifts
