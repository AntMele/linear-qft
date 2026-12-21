import UnitaryQFT.Quantum.Coherent
import UnitaryQFT.Fourier.Words

/-!
Section IV, from the overlap to a diamond-norm guarantee.

This file connects the explicit retained and omitted phases to the controlled
average and its calibrated circuit. The error of the correction for each
shift and the prescribed trace overlap are hypotheses. No bound on the gate
cost or implementation of those hypotheses is assumed in the derivation.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {P : ℕ} {B : Type} [Fintype B] [DecidableEq B]

abbrev Shift (P : ℕ) := Word P × Word P

/-- Two independent uniform shift registers. -/
def uniformShifts (P : ℕ) : Ket (Shift P) := pairKet (plus P) (plus P)

theorem shifts_len (P : ℕ) : len (uniformShifts P) = 1 := by
  rw [uniformShifts, pair_len, len_plus, one_mul]

/-- The entrywise correction for one fixed pair of shifts, including the factor 7/8. -/
def correctedTerm (Φ R : Angle P) (A : Sq (Word P)) (i : Shift P) : Sq (Word P) :=
  Matrix.of fun y x => (7 / 8 : ℂ) * (correctedPhase Φ R x y i.1 i.2 * A (y-i.2) (x+i.1))

theorem corrected_sum (Φ R : Angle P) (A : Sq (Word P)) :
    (∑ i, (↑(‖uniformShifts P i‖ ^ 2) : ℂ) • correctedTerm Φ R A i) =
      (7 / 8 : ℂ) • shiftAverage Φ R A := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, uniformShifts, pairKet, plus,
    norm_mul, mul_pow, norm_sc_sq, Fintype.sum_prod_type, correctedTerm, Matrix.of_apply,
    shiftAverage, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Errors in the controlled terms are averaged with their actual probabilities. -/
theorem weighted_error {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {v : Ket I}
    {X Y : I → Sq A} {δ : ℝ} (hv : len v = 1) (h : ∀ i, ‖X i - Y i‖ ≤ δ) :
    ‖(∑ i, (↑(‖v i‖ ^ 2) : ℂ) • X i) - (∑ i, (↑(‖v i‖ ^ 2) : ℂ) • Y i)‖ ≤ δ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖v i‖ ^ 2 * δ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, ← len_sq, hv, one_pow, one_mul]

/-- A controlled circuit implementing the corrected terms gives the desired coherent sum. -/
theorem shift_average_error {Φ R : Angle P} {A : Sq (Word P)} {J : Op (Word P) B}
    {U : Shift P → Sq B} {δ : ℝ}
    (corr : ∀ i, ‖zeroBlock J (U i) - correctedTerm Φ R A i‖ ≤ δ) :
    ‖zeroBlock (appendWork J (uniformShifts P)) (multiplex U) -
      (7 / 8 : ℂ) • shiftAverage Φ R A‖ ≤ δ := by
  rw [coherent_average, ← corrected_sum]
  exact weighted_error (shifts_len P) corr

/-- The prescribed overlap after removing the three normalization factors. -/
def targetOverlap : ℂ := (63 / 64 : ℂ) ^ 3

/-- The scalar removed in the final amplification. -/
def targetScale : ℂ := (7 / 8 : ℂ) * targetOverlap

theorem targetScale_large : 72 / 100 ≤ ‖targetScale‖ := by
  norm_num [targetScale, targetOverlap, norm_mul, norm_div, norm_pow]

omit [DecidableEq B] in
/-- The first inequality of the short-transform proof with explicit errors. -/
theorem overlap_error {Φ R : Angle P} {A : Sq (Word P)} {J : Op (Word P) B}
    {S : Sq B} {δ ε : ℝ} (split : ∀ u v, turn (Φ u v + R u v) = χ (u*v))
    (corr : ‖zeroBlock J S - (7 / 8 : ℂ) • shiftAverage Φ R A‖ ≤ δ)
    (overlap : ‖((retainedMatrix Φ)ᴴ * A).trace / (2 : ℂ) ^ P - targetOverlap‖ ≤ ε) :
    ‖zeroBlock J S - targetScale • qft P‖ ≤ δ + (7 / 8) * ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((7 / 8 : ℂ) • shiftAverage Φ R A) _).trans
    (add_le_add corr ?_)
  rw [averaging Φ R split, smul_smul, targetScale, ← sub_smul, ← mul_sub, norm_smul, norm_mul]
  refine le_trans (mul_le_of_le_one_right (by positivity) (iso_op_le (qft_iso P))) ?_
  norm_num
  linarith

variable {q r : ℕ} {A : Sq (Word (q*r))} {J : Op (Word (q*r)) B}
    {U : Shift (q*r) → Sq B} {δ ε : ℝ}

/-- The exact QFT appears in the joint estimate for the explicit calibrated unitary. -/
theorem shift_calibration (even : q/2 + q/2 = q) (hJ : IsIso J) (hu : ∀ i, IsIso (U i))
    (corr : ∀ i, ‖zeroBlock J (U i) - correctedTerm (near q r) (residual q r) A i‖ ≤ δ)
    (overlap : ‖((retainedMatrix (near q r))ᴴ * A).trace / (2 : ℂ) ^ (q*r) - targetOverlap‖ ≤ ε) :
    let K := appendWork J (uniformShifts (q*r))
    let L := withPhaseRegister K (2 ^ (q*r))
    let W := calibrated K (multiplex U) (2 ^ (q*r)) targetScale
    IsIso L ∧ IsIso W ∧
      ‖W * L - L * qft (q*r)‖ ≤ 20 * Real.sqrt (δ + (7 / 8) * ε + 1 / (2 : ℝ) ^ (q*r)) := by
  have he := overlap_error (split_words q r even) (shift_average_error corr) overlap
  exact calibration (appendWork_iso hJ (shifts_len _)) (multiplex_iso hu) (qft_iso _) he
    targetScale_large (by rw [sub_self, norm_zero]; positivity)

/-- Discard the phase, shift and original workspace registers, in that order. -/
theorem shift_calibration_diamond {D : Process B (Word (q*r))} (hD : Discards J D)
    (even : q/2 + q/2 = q) (hJ : IsIso J) (hu : ∀ i, IsIso (U i))
    (corr : ∀ i, ‖zeroBlock J (U i) - correctedTerm (near q r) (residual q r) A i‖ ≤ δ)
    (overlap : ‖((retainedMatrix (near q r))ᴴ * A).trace / (2 : ℂ) ^ (q*r) - targetOverlap‖ ≤ ε) :
    let K := appendWork J (uniformShifts (q*r))
    let L := withPhaseRegister K (2 ^ (q*r))
    let W := calibrated K (multiplex U) (2 ^ (q*r)) targetScale
    let discard := (readRight (B × Shift (q*r)) (Fin (2 ^ (q*r)))).seq
      ((readRight B (Shift (q*r))).seq D)
    Process.diamond ((Process.single (W * L)).seq discard) (fourierChannel (q*r)) ≤
      40 * Real.sqrt (δ + (7 / 8) * ε + 1 / (2 : ℝ) ^ (q*r)) := by
  obtain ⟨hl, hw, he⟩ := shift_calibration even hJ hu corr overlap
  have h := ((hD.append (shifts_len (q*r))).append
    (flat_len (N := 2 ^ (q*r)) (by positivity))).diamond hl hw (qft_iso _) he
  rw [← mul_assoc, show (2 : ℝ) * 20 = 40 by norm_num] at h
  exact h

end UnitaryQFT
