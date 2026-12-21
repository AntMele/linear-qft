import UnitaryQFT.Fourier.Comparisons

/-!
# Size of the ideal scalar

The width condition from Section IV.A gives a concrete estimate on
the change in the scalar due to comparisons. We keep the exact factor
in the matrix identity even when it is arbitrarily close to one.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT

variable {q k P : ℕ}

/-- The paper takes q at least 256 times the ceiling of log₂(2P). -/
theorem half_width (width : 256 * Nat.clog 2 (2*P) ≤ q) :
    4 * (P:ℝ)^128 ≤ (2:ℝ)^(q/2) := by
  calc
    _ ≤ (2*(P:ℝ))^128 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ ((2:ℝ)^Nat.clog 2 (2*P))^128 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) (2*P)
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- This also quantifies the statement rΔ = o(1), since r ≤ P. -/
theorem total_loss (even : q/2 + q/2 = q) (hP : 0 < P) (hq : q ≤ P)
    (width : 256 * Nat.clog 2 (2*P) ≤ q) (hk : k ≤ P) :
    (k:ℝ) * loss q ≤ 1 / (P:ℝ)^126 := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hlog : 2 * (1 + Real.log ((2:ℝ)^q)) ≤ 4 * P := by
    rw [Real.log_pow]
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hq' : (q:ℝ) ≤ P := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q)]
  calc
    _ ≤ (P:ℝ) * loss q := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (loss_nonneg q)
    _ ≤ (P:ℝ) * (4 * P / (4 * (P:ℝ)^128)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (loss_bound even).trans (div_le_div₀ (by positivity) hlog
        (by positivity) (half_width width))
    _ = _ := by field_simp

theorem overlap_size (even : q/2 + q/2 = q) (hP : 0 < P) (hq : q ≤ P)
    (width : 256 * Nat.clog 2 (2*P) ≤ q) (hk : k ≤ P) :
    1 - 1 / (P:ℝ)^126 ≤ (1-loss q)^k ∧ (1-loss q)^k ≤ 1 := by
  have lo := loss_nonneg q
  have hi := loss_le_one q
  constructor
  · have hb := one_add_mul_le_pow (a := -loss q) (by linarith) k
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
    exact (sub_le_sub_left (total_loss even hP hq width hk) 1).trans hb
  · exact pow_le_one₀ (by linarith) (by linarith)

/-- The scalar in the ideal word construction, including the factor 7/8
from the shift correction, with an explicit interval for its modulus. -/
theorem ideal_word_scalar (even : q/2 + q/2 = q) (hq : 0 < q)
    (hP : P = q * (2*(k+1))) (width : 256 * Nat.clog 2 (2*P) ≤ q) :
    let z := (7/8:ℂ) * (1-(loss q:ℂ))^k
    (7/8:ℂ) • shiftAverage (near q (2*(k+1))) (residual q (2*(k+1)))
      (comparisonBlock q k) = z • qft (q*(2*(k+1))) ∧
    7/8 * (1 - 1 / (P:ℝ)^126) ≤ ‖z‖ ∧ ‖z‖ ≤ 7/8 ∧ 72/100 ≤ ‖z‖ := by
  have hqP : q ≤ P := by
    rw [hP]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hkP : 2*(k+1) ≤ P := by
    rw [hP]
    exact Nat.le_mul_of_pos_left _ hq
  have hz : ‖(7/8:ℂ) * (1-(loss q:ℂ))^k‖ = 7/8 * (1-loss q)^k := by
    rw [norm_mul, norm_pow,
      show 1 - (loss q:ℂ) = Complex.ofReal (1-loss q) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (loss_le_one q))]
    norm_num
  have hpow : 8 ≤ (P:ℝ)^126 := by
    exact le_trans (show (8:ℝ) ≤ 2^126 by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ P by omega)) 126)
  have he : 1 / (P:ℝ)^126 ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hpow
  obtain ⟨hl,hu⟩ := overlap_size even (by omega : 0 < P) hqP width (by omega : k ≤ P)
  dsimp only
  rw [averaged_comparisons _ _ even, smul_smul, hz]
  exact ⟨rfl, by linarith, by linarith, by linarith⟩

end UnitaryQFT
