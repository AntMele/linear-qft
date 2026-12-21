/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Adapted for Lean 4.24 from CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral in CSLib Frontier.
-- See LICENSE and README.md in this directory.
import Mathlib

/-! The two-lift proof uses only real symmetric diagonalization and
Parseval. The quadratic form follows by changing eigenbasis. -/
namespace Cslib.ForMathlib.Matrix

open scoped _root_.Matrix

section RealSymmetric

variable {m' : Type*} [Fintype m'] [DecidableEq m'] {B : _root_.Matrix m' m' ℝ}

/-- For a real symmetric (Hermitian) matrix `B`, the orthogonal eigenvector matrix `U` satisfies
`U * Uᵀ = 1`. -/
@[simp]
theorem IsHermitian.eigenvectorUnitary_mul_transpose_self (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ) *
      (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ = 1 := by
  simpa only [unitary.coe_star, _root_.Matrix.star_eq_conjTranspose,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_mul_star_self hB.eigenvectorUnitary

/-- Real symmetric spectral diagonalization: `B = U * diagonal hB.eigenvalues * Uᵀ`. -/
theorem IsHermitian.eq_mul_diagonal_mul_transpose (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ) * _root_.Matrix.diagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ := by
  simpa only [_root_.Matrix.star_eq_conjTranspose,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hB.spectral_theorem

/-- Orthogonal Parseval norm identity in the real eigenbasis:
`∑ s, ((Uᵀ *ᵥ v) s) ^ 2 = ∑ x, v x ^ 2`. -/
@[simp]
theorem IsHermitian.sum_sq_transpose_mulVec_eigenvectorUnitary (hB : B.IsHermitian)
    (v : m' → ℝ) :
    ∑ s : m', ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) s ^ 2 =
      ∑ x : m', v x ^ 2 := by
  have hdot : ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) ⬝ᵥ
      ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) = v ⬝ᵥ v := by
    calc _ = (v ᵥ* (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)) ⬝ᵥ
          ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) := by
            rw [_root_.Matrix.mulVec_transpose]
      _ = v ⬝ᵥ v := by
            rw [← _root_.Matrix.dotProduct_mulVec, _root_.Matrix.mulVec_mulVec,
              IsHermitian.eigenvectorUnitary_mul_transpose_self hB, _root_.Matrix.one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Expand the quadratic form directly in the real eigenbasis. -/
theorem IsHermitian.quadratic_form (hB : B.IsHermitian) (v : m' → ℝ) :
    v ⬝ᵥ (B *ᵥ v) = ∑ i, hB.eigenvalues i *
      ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) i ^ 2 := by
  conv_lhs => rw [IsHermitian.eq_mul_diagonal_mul_transpose hB]
  rw [← _root_.Matrix.mulVec_mulVec,← _root_.Matrix.mulVec_mulVec,
    _root_.Matrix.dotProduct_mulVec,← _root_.Matrix.mulVec_transpose,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.Matrix.mulVec_diagonal]
  ring

end RealSymmetric
end Cslib.ForMathlib.Matrix
