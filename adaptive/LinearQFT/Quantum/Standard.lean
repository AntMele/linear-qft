import LinearQFT.Quantum.TraceNorm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Comparison with the operator norm on Euclidean space and the usual
unhalved trace and diamond norms. All tests are on arbitrary matrices.
-/

noncomputable section
namespace LinearQFT
open Matrix NormCheck
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem op_norm_iff (U : Op A B) {d : ℝ} (hd : 0 ≤ d) :
    OpLE U d ↔ ‖U‖ ≤ d := by
  constructor
  · intro h
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hd
    intro x
    exact h (WithLp.ofLp x)
  · intro h x
    exact (Matrix.l2_opNorm_mulVec U (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right h (len_nonneg _))

omit [DecidableEq B] in
theorem operator_error_iff (U V : Op A B) {d : ℝ} (hd : 0 ≤ d) :
    Near U V d ↔ ‖U-V‖ ≤ d := op_norm_iff _ hd

theorem diamond_iff (F G : Process A B) (ε : ℝ) :
    F.DiamondLE G ε ↔
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Sq (A × R)), traceNorm X ≤ 1 →
        traceNorm ((F.withRef R).act X - (G.withRef R).act X) ≤ ε := by
  simp only [Process.DiamondLE,NormCheck.standard]

end LinearQFT
