import UnitaryQFT.Inverse.Cutoff
import UnitaryQFT.Fourier.Scale

/-!
Appendix M. Apply the inverse series to the actual two-layer comparison
probability of Appendix C. We exhibit a contractive scalar and bound
the residual error after multiplying it by the normalized overlap.
-/

noncomputable section
namespace UnitaryQFT.Inverse
open LinearQFT Matrix Finset

variable {P p K q k : ℕ}

/-- The scalar obtained by keeping all ordered terms through degree K. -/
def normalizer (q k K : ℕ) : ℂ :=
  (63 / 64 : ℂ) * ∑ j ∈ range (K+1), term k (loss q) j

theorem normalizer_contract (small : k * loss q ≤ 1 / 64) (K : ℕ) :
    ‖normalizer q k K‖ ≤ 1 := by
  let a := (k : ℝ) * loss q
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (loss_nonneg _)
  have ha' : a ≤ 1 / 64 := small
  have hg := hasSum_geometric_of_lt_one ha (by linarith)
  have bound : ‖∑ j ∈ range (K+1), term k (loss q) j‖ ≤ (1-a)⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun j => a ^ j) ?_) ?_
    · intro j _
      simpa only [a, Complex.norm_real, Real.norm_of_nonneg (loss_nonneg q)] using
        term_norm k (loss q) j
    · exact hg.tsum_eq ▸ hg.summable.sum_le_tsum _ (fun j _ => pow_nonneg ha j)
  rw [normalizer, norm_mul]
  have c : ‖(63 / 64 : ℂ)‖ = 63 / 64 := by norm_num
  rw [c]
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 63/64)).trans
    (by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith)

/-- The overlap used here is the trace of the two matrices from Appendix C.
The error estimate holds for every isometric final transform U. -/
theorem normalize_overlap (even : q/2 + q/2 = q) (hP : P = 2 ^ p) (large : 64 ≤ P)
    (hq : q ≤ P) (width : 256 * Nat.clog 2 (2*P) ≤ q) (hk : k ≤ P) (hK : P ≤ p*K)
    (U : Sq (Pairs q k)) (hU : Uᴴ * U = 1) :
    ‖normalizer q k K‖ ≤ 1 ∧
    ‖normalizer q k K *
      (((U * ordered q k)ᴴ * (U * testedLayers q k)).trace / (2:ℂ)^(q*(2*(k+1)))) -
      (63 / 64 : ℂ)‖ ≤ 1 / 2 ^ P := by
  have hp : 0 < p := by
    by_contra! h
    rw [show p = 0 by omega, pow_zero] at hP
    omega
  have large' : (64 : ℝ) ≤ P := by exact_mod_cast large
  have hpos : (0 : ℝ) < P := by linarith
  have bound : 1 / (P : ℝ)^126 ≤ 1 / P :=
    one_div_le_one_div_of_le hpos (by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (show 1 ≤ 126 by decide))
  have small := (total_loss even (by omega : 0 < P) hq width hk).trans bound
  have hloss : loss q ≤ 1 / P := by
    have h := (total_loss even (by omega : 0 < P) hq width (show 1 ≤ P by omega)).trans bound
    simpa using h
  have h64 : (1 : ℝ) / P ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) large'
  refine ⟨normalizer_contract (small.trans h64) K, ?_⟩
  have hnorm : ‖(loss q : ℂ)‖ = loss q :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (loss_nonneg _))
  have hlt : ‖(loss q : ℂ)‖ < 1 := by rw [hnorm]; linarith
  have ht := inverse_tail_dyadic (m := k) hlt hp hK (by rw [hnorm]; simpa [hP] using small)
  let a := (1 - (loss q : ℂ)) ^ k
  have ha : a ≠ 0 := by
    apply pow_ne_zero
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact hlt.false
  have ha' : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_pow, show 1 - (loss q : ℂ) = ↑(1 - loss q) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (loss_le_one q))]
    exact pow_le_one₀ (sub_nonneg.mpr (loss_le_one q)) (by linarith [loss_nonneg q])
  let s := ∑ j ∈ range (K+1), term k (loss q) j
  rw [comparison_overlap q k U hU]
  change ‖(63 / 64 : ℂ) * s * a - 63 / 64‖ ≤ _
  rw [show (63 / 64 : ℂ) * s * a - 63 / 64 = (63 / 64 : ℂ) * ((s - 1 / a) * a) by
        rw [sub_mul, div_mul_cancel₀ _ ha]; ring, norm_mul, norm_mul, norm_sub_rev s]
  have hc : ‖(63 / 64 : ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ha').trans ht)

/-- The precise coefficient 16 q k P^4 / L from the grouped expansion
satisfies the cutoff hypothesis at the word width chosen in Section IV. -/
theorem grouped_tail (hp : 0 < p) (hP : P = 2 ^ p) (large : 8 ≤ P)
    (hq : q ≤ P) (width : 256 * Nat.clog 2 (2*P) ≤ q) (hk : k ≤ P) (hK : P ≤ p*K) :
    let a := 16 * (q : ℝ) * k * (P : ℝ)^4 / 2^(q/2)
    (∑' j, lossMajorant a (1 / (P : ℝ)^2) (j+(K+1))) ≤ 1 / 2 ^ P := by
  have large' : (8 : ℝ) ≤ P := by exact_mod_cast large
  have hpos : (0 : ℝ) < P := by linarith
  have hq' : (q : ℝ) ≤ P := by exact_mod_cast hq
  have hk' : (k : ℝ) ≤ P := by exact_mod_cast hk
  refine loss_cutoff hp hP large hK (by positivity) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 16 * (P : ℝ) * P * (P : ℝ)^4 * (P : ℝ)^2 := by gcongr
    _ ≤ 4 * (P : ℝ)^9 := by
      rw [show 16 * (P : ℝ) * P * (P : ℝ)^4 * (P : ℝ)^2 = 4 * (4 * (P : ℝ)^8) by ring,
        show (P : ℝ)^9 = P * (P : ℝ)^8 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by norm_num)
    _ ≤ 4 * (P : ℝ)^128 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by norm_num)
    _ ≤ _ := half_width width

end UnitaryQFT.Inverse
