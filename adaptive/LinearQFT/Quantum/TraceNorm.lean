import LinearQFT.Quantum.Sum

/-! Equivalence of the dual definition with the trace of the positive square root of the Gram matrix. -/

noncomputable section
namespace LinearQFT.NormCheck
open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def traceNorm (X : Sq A) : ℝ := (CFC.sqrt (Xᴴ * X)).trace.re

theorem standard (X : Sq A) (d : ℝ) : TraceLE X d ↔ traceNorm X ≤ d := by
  let R := CFC.sqrt (Xᴴ * X)
  have hr : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hh : R * R = Xᴴ * X :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg
  let U : Sq A := hr.1.eigenvectorUnitary
  let s := hr.1.eigenvalues
  have hs : ∀ i, 0 ≤ s i := hr.eigenvalues_nonneg
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hr.1.eigenvectorUnitary.property)
  have hv : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hr.1.eigenvectorUnitary.property)
  have ha : Uᴴ * R * U = diagR s := hr.1.star_mul_self_mul_eq_diagonal
  have hb : (X*U)ᴴ * (X*U) = diagR s * diagR s := by
    calc
      _ = Uᴴ * (Xᴴ * X) * U := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = (Uᴴ * R * U) * (Uᴴ * R * U) := by
        rw [← hh]
        simp only [Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ _ |>.symm,hu,Matrix.one_mul]
      _ = _ := by rw [ha]
  have hc : traceNorm X = ∑ i, s i := by
    have ht := congrArg Matrix.trace ha
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,trace_diag] at ht
    exact (congrArg Complex.re ht).trans (Complex.ofReal_re _)
  rw [hc,← dual hs hb]
  constructor
  · exact unitary_right X U (isIso_gram U hv)
  · intro h
    have ho := unitary_right _ Uᴴ
      (isIso_gram _ (by rw [conjTranspose_conjTranspose,hu])) h
    rwa [Matrix.mul_assoc,hu,Matrix.mul_one] at ho

end LinearQFT.NormCheck
