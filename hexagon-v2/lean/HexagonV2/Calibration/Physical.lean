import HexagonV2.Calibration.Threshold
import HexagonV2.PerWord.Single

/-!
# Amplification with arbitrary certified thresholds

These statements allow a threshold obtained from approximate data to be used
in the physical construction. The cubic coefficient of the word block always
uses the actual threshold, including when raising it to the batch size.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open HexagonV2.PerWord HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation Matrix
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {p a : ℕ} {z : ℝ}

variable {J : Op A B} {U : Sq B} {V : Sq A}

theorem Valid.normalized_joint (ha : Valid p a z) (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (he : ‖zeroBlock J U - (z:ℂ) • V‖ ≤ 1/(2:ℝ)^p) :
    let K := withPhaseRegister J (2^(p+1))
    let W := normalizedCircuit J U p a
    ‖W * K - K * V‖^2 ≤ 40/(2:ℝ)^p := by
  have hf := ha.unit
  have hr := ha.approx
  have hs : zeroBlock (withPhaseRegister J (2^(p+1))) (applyPhase U (signs p a)) =
      (fraction p a:ℂ) • zeroBlock J U := by rw [phase_block,mean_signs ha.le]
  have h₁ : ‖(fraction p a:ℂ) * (z:ℂ) - (2:ℂ)⁻¹‖ ≤ 1/(2:ℝ)^p := by
    rw [show (fraction p a:ℂ) * (z:ℂ) - (2:ℂ)⁻¹ =
      ↑(fraction p a*z-1/2) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
    exact hr
  have h₂ : ‖(fraction p a:ℂ)‖ * (1/(2:ℝ)^p) ≤ 1/(2:ℝ)^p := by
    rw [Complex.norm_real,Real.norm_of_nonneg hf.1]
    exact mul_le_of_le_one_left (by positivity) hf.2
  apply (amplify_scaled_bound (withPhaseRegister_iso hJ (by positivity))
    (applyPhase_iso hU (fourPhase_unit _ _ _)) hV hs he).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by norm_num : (0:ℝ) ≤ 20)).trans
    (le_of_eq (by ring))

noncomputable def amplitude (p a : ℕ) (z : ℝ) := gain (fraction p a * z)

theorem Valid.gain_bounds (hv : Valid p a z) (hp : 3 ≤ p) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    amplitude p a z ∈ Set.Icc (0:ℝ) 1 ∧ 1 - amplitude p a z ≤ 8*(1/(2:ℝ)^p)^2 := by
  have hb := hv.unit
  have h := hv.approx
  let x := fraction p a * z
  have ht : 0 ≤ x := mul_nonneg hb.1 (by linarith [hz.1])
  have hu : x ≤ 1 := mul_le_one₀ hb.2 (by linarith [hz.1]) hz.2
  have hs : (1-2*x)^2 ≤ 4*(1/(2:ℝ)^p)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    change (x - 1/2)^2 ≤ _ at hh
    nlinarith
  have h₀ : 0 ≤ 1-amplitude p a z := by
    rw [amplitude,deficit]
    exact mul_nonneg (sq_nonneg _) (by change 0 ≤ 1+x; linarith)
  have he : 1-amplitude p a z ≤ 8*(1/(2:ℝ)^p)^2 := by
    rw [amplitude,deficit]
    change (1-2*x)^2*(1+x) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (1-2*x))]
  have hl : 1/(2:ℝ)^p ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by simpa [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
  have hn := pow_le_pow_left₀ (by positivity) hl 2
  exact ⟨⟨by linarith, by linarith⟩, he⟩

theorem Valid.gain_power (hv : Valid p a z) (hp : 3 ≤ p) (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    {k : ℕ} (hk : k ≤ 2^(p-1)) :
    amplitude p a z ^ k ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := hv.gain_bounds hp hz
  apply power_lower ha hb
  have h₁ : (k:ℝ)*2 ≤ 2^p := by
    exact_mod_cast (show k*2 ≤ 2^p by
      simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)] using
        Nat.mul_le_mul_right 2 hk)
  have h₂ : (8:ℝ) ≤ 2^p := by
    simpa [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  field_simp
  nlinarith

noncomputable def word (U : Sq (A × B)) (b : B) (p a : ℕ) :=
  ordinary (p+1) (normalizedCircuit (init A b) U p a)

theorem word_iso {U : Sq (A × B)} (hu : IsIso U) (b : B) (p a : ℕ) :
    IsIso (word U b p a) :=
  ordinary_iso (normalized_iso (init_iso _) hu _ _)

theorem Valid.one_block (hv : Valid p a z) {U : Sq (A × B)} {F : Sq A} {b : B}
    (hu : IsIso U) (hF : IsIso F)
    (he : zeroBlock (init A b) U = (z:ℂ) • F) :
    zeroBlock (init A (b,(0:Word (p+1)))) (word U b p a) = (amplitude p a z:ℂ) • F := by
  have hc := hv.le
  have hw : IsIso (applyPhase U (signs p a)) := applyPhase_iso hu (fourPhase_unit _ _ _)
  rw [word,coin_block,normalizedCircuit,amplify_cubic
    (withPhaseRegister_iso (init_iso b) (by positivity)) hw,
    phase_block,mean_signs hc,he,smul_smul (fraction p a:ℂ) (z:ℂ) F,← Complex.ofReal_mul]
  exact cubic_exact hF _

end HexagonV2.Calibration
