import LinearQFT.Quantum.Composition

/-! A trace-norm test for a pure target. The test is the reflection I − 2|x⟩⟨x|. -/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped ComplexConjugate

variable {A : Type} [Fintype A]

theorem pure_idem {x : Ket A} (h : len x = 1) :
    pureState x * pureState x = pureState x := by
  rw [pureState, vecMulVec_mul_vecMulVec, ← len_sq_complex, h]
  simp

theorem trace_pure_mul (x y : Ket A) :
    (pureState x * pureState y).trace = (‖star x ⬝ᵥ y‖ : ℂ)^2 := by
  rw [pureState, pureState, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul,
    trace_vecMulVec, dotProduct_comm x, star_dotProduct y x]
  simp only [smul_eq_mul, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
    Complex.ofReal_pow]

variable [DecidableEq A]

def reflection (x : Ket A) : Sq A := 1 - (2:ℂ) • pureState x

theorem reflection_iso {x : Ket A} (h : len x = 1) : IsIso (reflection x) := by
  apply isIso_gram
  have he : (pureState x)ᴴ = pureState x := by
    rw [pureState, conjTranspose_vecMulVec, star_star]
  rw [reflection, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, he,
    star_ofNat, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, pure_idem h, smul_smul]
  module

theorem reflection_pure (x y : Ket A) :
    (reflection x * pureState y).trace.re = len y^2 - 2 * ‖star x ⬝ᵥ y‖^2 := by
  rw [reflection, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub,
    trace_smul, smul_eq_mul, trace_pure, trace_pure_mul]
  norm_cast

theorem reflection_self {x : Ket A} (h : len x = 1) :
    (reflection x * pureState x).trace.re = -1 := by
  rw [reflection_pure, ← len_sq_complex, h]
  norm_num

/-- If every unnormalized branch has at most half its mass on the target
then the unhalved trace error is at least one, independent of branch weights. -/
theorem error_of_low_overlap {B : Type} [Fintype B] (F : Process B A)
    {x : Ket A} (hx : len x = 1) (y : Ket B)
    (hbad : ∀ i, 2 * ‖star x ⬝ᵥ (F.K i *ᵥ y)‖^2 ≤ len (F.K i *ᵥ y)^2)
    {d : ℝ} (hd : TraceLE (F.act (pureState y) - pureState x) d) : 1 ≤ d := by
  have hg : 0 ≤ (reflection x * F.act (pureState y)).trace.re := by
    rw [Process.act, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_nonneg fun i _ => ?_
    rw [pure_evolve, reflection_pure]
    exact sub_nonneg.mpr (hbad i)
  have he := (Complex.re_le_norm _).trans (hd _ (reflection_iso hx).op)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, reflection_self hx] at he
  linarith

end LinearQFT
