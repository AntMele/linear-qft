import Bridge.Output

/-! Recover the operator bound by testing vectors of equal length. -/
namespace LinearQFT.Bridge
open Matrix

theorem dual_estimate {A : Type} [Fintype A] {U : Sq A} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x y : Ket A, ‖(star x ⬝ᵥ (U *ᵥ y)) + star (star x ⬝ᵥ (U *ᵥ y))‖ ≤
      δ * (len x ^ 2 + len y ^ 2)) : OpLE U δ := by
  intro y
  by_cases hy : len y = 0
  · have hy' : y = 0 := WithLp.toLp_injective 2 (by
      rw [WithLp.toLp_zero]
      exact norm_eq_zero.mp hy)
    simp [hy',len]
  by_cases hu : len (U *ᵥ y) = 0
  · rw [hu]
    exact mul_nonneg hd (len_nonneg _)
  have hy' := lt_of_le_of_ne (len_nonneg _) (Ne.symm hy)
  have hu' := lt_of_le_of_ne (len_nonneg _) (Ne.symm hu)
  have ht := h ((len y : ℂ) • (U *ᵥ y)) ((len (U *ᵥ y) : ℂ) • y)
  rw [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← len_sq_complex] at ht
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, len_smul] at ht
  rw [Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg hy'.le,
    Complex.norm_of_nonneg hu'.le] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2 * len y * len (U *ᵥ y)^2 by positivity)
  linarith only [ht]

end LinearQFT.Bridge
