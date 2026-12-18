import LinearQFT.Resource.Weyl

/-!
Averaging over the two independent uniform shifts exactly removes the
off-diagonal terms in the labeled Fourier Choi basis.
-/

noncomputable section
namespace LinearQFT.Resource
open Matrix Finset
open scoped ComplexConjugate

variable {p : ℕ}

theorem osc_swap (l z : Pair p) : osc z l = conj (osc l z) := by
  rw [osc, osc, ← χ_neg]
  congr 1
  ring

theorem osc_cancel (i j z : Pair p) :
    osc z i * conj (osc z j) = osc (j-i) z := by
  rw [osc_swap i z, ← osc_swap z j, osc_sub]

/-- The factor 1/M² is the uniform probability of the two random words. -/
def twirl (v : Ket (Pair p)) : Sq (Pair p) :=
  ∑ z : Pair p, (invM p * invM p) • pureState (randomize z *ᵥ v)

def weights (v : Ket (Pair p)) (l : Label p) : ℝ := ‖coeff v l‖^2

def mixture (w : Label p → ℝ) : Sq (Pair p) :=
  ∑ l, (w l : ℂ) • pureState (labeled l)

theorem weight_nonneg (v : Ket (Pair p)) (l : Label p) : 0 ≤ weights v l := sq_nonneg _

theorem weights_sum {v : Ket (Pair p)} (h : len v = 1) : ∑ l, weights v l = 1 := by
  simp only [weights, ← len_sq, parseval, h, one_pow]

theorem randomize_frame (z : Pair p) :
    randomize z * frame p = frame p * diagonal (osc z) := by
  ext i l
  rw [mul_diagonal, mul_comm]
  exact congrFun (eigen z l) i

theorem rotated_coeff (z : Pair p) (v : Ket (Pair p)) :
    randomize z *ᵥ v = frame p *ᵥ (diagonal (osc z) *ᵥ coeff v) := by
  rw [mulVec_mulVec, ← randomize_frame, ← mulVec_mulVec, expansion]

theorem avg_relative_phase (i j : Label p) :
    (∑ z : Pair p, (invM p * invM p) * (osc z i * conj (osc z j))) =
      if i = j then 1 else 0 := by
  simp only [osc_cancel, ← mul_sum, osc_sum, sub_eq_zero]
  by_cases h : i = j
  · simp [h, invM]
    field_simp
  · simp [h, Ne.symm h]

theorem twirl_diagonal (v : Ket (Pair p)) :
    (∑ z : Pair p, (invM p * invM p) • pureState (diagonal (osc z) *ᵥ coeff v)) =
      diagonal (fun l => (weights v l : ℂ)) := by
  ext i j
  have he (z : Pair p) :
      invM p * invM p * ((osc z i * coeff v i) * conj (osc z j * coeff v j)) =
        invM p * invM p * (osc z i * conj (osc z j)) * (coeff v i * conj (coeff v j)) := by
    rw [map_mul]
    ring
  simp only [Matrix.sum_apply, smul_apply, smul_eq_mul, pureState, vecMulVec_apply,
    Pi.star_apply, Complex.star_def, diag_vec, he, ← sum_mul, avg_relative_phase,
    diagonal_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, one_mul, Complex.mul_conj, weights, Complex.sq_norm, if_pos rfl]
  · simp [h]

theorem mixture_eq (w : Label p → ℝ) :
    mixture w = frame p * diagonal (fun l => (w l : ℂ)) * (frame p)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mixture, Matrix.sum_apply, smul_apply, smul_eq_mul, pureState,
    vecMulVec_apply, mul_diagonal,
    conjTranspose_apply, frame, of_apply, Pi.star_apply]
  apply sum_congr rfl
  intro l _
  ring

theorem twirl_eq (v : Ket (Pair p)) : twirl v = mixture (weights v) := by
  rw [mixture_eq, ← twirl_diagonal, Matrix.mul_sum, Matrix.sum_mul]
  unfold twirl
  apply sum_congr rfl
  intro z _
  rw [rotated_coeff, Matrix.mul_smul, Matrix.smul_mul, pure_evolve]

end LinearQFT.Resource
