import UnitaryQFT.Listing.Uniform

/-! A trace test for the tiny circuits used to construct the Fourier seed. We charge the full dimension when passing from the average squared error to joint error. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Fintype A] [Fintype B] {U V : Op A B} {d : ℝ}

theorem gram_sum (R : Op A B) :
    (Rᴴ * R).trace.re = ∑ i, ∑ j, ‖R i j‖^2 := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ←Complex.ofReal_pow, Complex.ofReal_re]

theorem trace_bound (h : Near U V d) :
    ((U-V)ᴴ * (U-V)).trace.re ≤ Fintype.card A * d^2 := by
  classical
  rw [gram_sum,sum_comm]
  have hc (j : A) : ∑ i, ‖(U-V) i j‖^2 ≤ d^2 := by
    have hh := h (basis j)
    rw [len_basis,mul_one,mul_basis] at hh
    exact (len_sq _).symm.le.trans (pow_le_pow_left₀ (len_nonneg _) hh 2)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=univ) (fun j _ => hc j)

theorem of_trace (hd : 0 ≤ d) (h : ((U-V)ᴴ * (U-V)).trace.re ≤ d^2) : Near U V d := by
  intro x
  rw [←sq_le_sq₀ (len_nonneg _) (mul_nonneg hd (len_nonneg _)),len_sq,mul_pow]
  rw [gram_sum] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hh := cauchy (star ((U-V) i)) x
  rw [star_star] at hh
  have he := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow,len_sq] at he
  simpa only [Pi.star_apply,norm_star] using he

variable [DecidableEq A]

theorem trace_identity (hu : IsIso U) (hv : IsIso V) :
    ((U-V)ᴴ * (U-V)).trace.re =
      2*((Fintype.card A : ℝ) - (Vᴴ * U).trace.re) := by
  have hc : Uᴴ * V = (Vᴴ * U)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hu.gram,hv.gram,hc]
  simp only [trace_sub,trace_one,trace_conjTranspose,Complex.sub_re,
    Complex.natCast_re,Complex.star_def,Complex.conj_re]
  ring

end UnitaryQFT.Preprocessing.Bootstrap
