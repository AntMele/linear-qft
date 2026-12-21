import UnitaryQFT.Fourier.Kernel
import UnitaryQFT.Inverse.Power

/-!
Appendix M. For displacements of magnitude at least D the long kernel
can be expanded using shorter averages. The signed average below has
exactly two choices of sign and two indices in the range [0,H).
-/

noncomputable section
namespace UnitaryQFT.Inverse
open Finset LinearQFT
open scoped ComplexConjugate

variable {H M P : ℕ} {ω : ℂ}

/-- The length-H mean of the phase powers. -/
def shortMean (H : ℕ) (ω : ℂ) : ℂ := (∑ h ∈ range H, ω ^ h) / (H : ℂ)

/-- Summing over h < b implements the comparison test. -/
def triangular (H : ℕ) (ω : ℂ) : ℂ :=
  (∑ b ∈ range H, ∑ h ∈ range b, ω ^ h) / (H : ℂ) ^ 2

def signed (M H : ℕ) (ω : ℂ) : ℂ :=
  (∑ e ∈ range 2, ∑ b ∈ range H, ∑ h ∈ range b, (-1 : ℂ) ^ e * ω ^ (h + M * e)) /
    (2 * (H : ℂ) ^ 2)

/-- A finite geometric sum without dividing by 1 - ω. -/
theorem geometric (M : ℕ) (ω : ℂ) :
    (1 - ω) * (∑ h ∈ range M, ω ^ h) = 1 - ω ^ M := by
  rw [mul_comm, ← neg_sub ω 1, mul_neg, geom_sum_mul, neg_sub]

theorem triangular_eq (hH : 0 < H) (ω : ℂ) :
    1 - shortMean H ω = H * (1 - ω) * triangular H ω := by
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have step : (1 - ω) * (∑ b ∈ range H, ∑ h ∈ range b, ω ^ h) =
      (H : ℂ) - ∑ b ∈ range H, ω ^ b := by
    rw [mul_sum]
    simp only [geometric, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [shortMean, triangular, ← mul_div_assoc, mul_assoc (H : ℂ), step]
  field_simp

theorem signed_eq (M H : ℕ) (ω : ℂ) :
    signed M H ω = (1 - ω ^ M) * triangular H ω / 2 := by
  rw [signed, sum_range_succ, sum_range_one, triangular]
  simp only [pow_zero, one_mul, mul_zero, add_zero, pow_one, mul_one, pow_add, neg_mul,
    sum_neg_distrib, ← sum_mul]
  ring

/-- The factor 2H/M is explicit, and the geometric series has ratio A_H. -/
theorem small_kernel_series (M : ℕ) (hH : 0 < H) (small : ‖shortMean H ω‖ < 1) :
    HasSum (fun l : ℕ => 2 * H / (M : ℂ) * signed M H ω * shortMean H ω ^ l)
      (shortMean M ω) := by
  have hne : 1 - shortMean H ω ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at small
    exact small.false
  have he : 2 * H / (M : ℂ) * signed M H ω =
      shortMean M ω * (1 - shortMean H ω) := by
    rw [signed_eq, ← geometric, triangular_eq hH, shortMean]
    ring
  simpa only [he, mul_assoc, mul_inv_cancel₀ hne, mul_one] using
    (hasSum_geometric_of_norm_lt_one small).mul_left (2 * H / (M : ℂ) * signed M H ω)

/-- The signed average is contractive, since every selected phase has modulus one. -/
theorem signed_bound (M H : ℕ) (hn : ‖ω‖ = 1) : ‖signed M H ω‖ ≤ 1 := by
  have ht : ‖triangular H ω‖ ≤ 1 := by
    by_cases h : H = 0
    · simp [h, triangular]
    rw [triangular, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _ ∈ range H, (H : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro b hb
        refine (norm_sum_le _ _).trans ?_
        simp [norm_pow, hn, (mem_range.mp hb).le]
      _ = _ := by simp [sq]
  rw [signed_eq, norm_div, norm_mul]
  have hω : ‖1 - ω ^ M‖ ≤ 2 := by
    simpa [hn, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (ω ^ M)
  norm_num
  nlinarith [norm_nonneg (triangular H ω)]

/-- The distance to the nearest integer is bounded on both signs of the
displacement, including the negative endpoint -M/2. -/
theorem phase_chord {D c j : ℝ} (hm : 0 < M) (hd : 1 ≤ D) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hj : D ≤ |j|) (hmax : |j| ≤ (M : ℝ)/2) :
    4 * ((D-1) / M) ≤ ‖turn ((c-j) / M) - 1‖ := by
  have hm' : (0 : ℝ) < M := by positivity
  have ht : 0 ≤ (D-1) / M := div_nonneg (by linarith) hm'.le
  have hneg (x : ℝ) : ‖turn (-x) - 1‖ = ‖turn x - 1‖ := by
    rw [turn, mul_neg, phase_neg, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, map_one]
    rfl
  rcases le_total 0 j with hj0 | hj0
  · rw [abs_of_nonneg hj0] at hj hmax
    rw [← neg_sub j c, neg_div]
    refine chord_lower _ _ ht (div_le_div_of_nonneg_right (by linarith) hm'.le) ?_
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hm']
    linarith
  · rw [abs_of_nonpos hj0] at hj hmax
    rw [← hneg]
    refine chord_lower _ _ ht (div_le_div_of_nonneg_right (by linarith) hm'.le) ?_
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hm']
    linarith

/-- At the shortened length H = M P² / D the geometric ratio is at most 1/P². -/
theorem shortMean_bound {D c j : ℝ} (hm : 0 < M) (hp : 0 < P) (hH : 0 < H)
    (length : (H : ℝ) * D = M * (P : ℝ)^2) (hd : 2 ≤ D) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hj : D ≤ |j|) (hmax : |j| ≤ (M : ℝ)/2) :
    ‖shortMean H (turn ((c-j)/M))‖ ≤ 1 / (P : ℝ)^2 := by
  let ω := turn ((c-j)/M)
  let S := ∑ h ∈ range H, ω ^ h
  have hω : ‖ω‖ = 1 := norm_turn _
  have half : 2 * D / M ≤ ‖1 - ω‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (phase_chord hm (by linarith : 1 ≤ D) hc hc' hj hmax)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he : 2 * D / M * ‖S‖ ≤ 2 := by
    calc
      _ ≤ ‖1 - ω‖ * ‖S‖ := mul_le_mul_of_nonneg_right half (norm_nonneg _)
      _ = ‖1 - ω ^ H‖ := by unfold S; rw [← norm_mul, geometric]
      _ ≤ 2 := by simpa [hω, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (ω ^ H)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at he
  rw [shortMean, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
  change ‖S‖ * (P : ℝ)^2 ≤ 1 * H
  apply le_of_mul_le_mul_left _ (show 0 < D by linarith)
  calc
    _ = D * ‖S‖ * (P : ℝ)^2 := by ring
    _ ≤ M * (P : ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by rw [← length]; ring

/-- The kernel in the displacement formula, with the signed geometric expansion. -/
theorem displacement_series {D c j : ℝ} (hm : 0 < M) (hp : 2 ≤ P) (hH : 0 < H)
    (length : (H : ℝ) * D = M * (P : ℝ)^2) (hd : 2 ≤ D) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hj : D ≤ |j|) (hmax : |j| ≤ (M : ℝ)/2) :
    let w := turn ((c-j)/M)
    HasSum (fun l : ℕ => 2 * H / (M : ℂ) * signed M H w * shortMean H w ^ l)
      (kernel M (c-j)) := by
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast hp
  apply small_kernel_series M hH
  exact lt_of_le_of_lt (shortMean_bound hm (by omega : 0 < P) hH length hd hc hc' hj hmax)
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

/-- The two conjugate factors use independent lengths but share ω. -/
theorem paired_bound {s : ℝ} (hn : ‖ω‖ = 1) (hs : ‖shortMean H ω‖ ≤ s) (M l k : ℕ) :
    ‖(signed M H ω * shortMean H ω ^ l) * conj (signed M H ω * shortMean H ω ^ k)‖ ≤
      s ^ (l+k) := by
  rw [norm_mul, Complex.norm_conj, pow_add]
  have h (n : ℕ) : ‖signed M H ω * shortMean H ω ^ n‖ ≤ s ^ n := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (signed_bound M H hn)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hs _)
  exact mul_le_mul (h l) (h k) (norm_nonneg _) ((norm_nonneg _).trans (h l))

/-- The common coefficient bound on both sides of the short-kernel cutoff. -/
theorem bin_weight {D L p : ℝ} (hd : 0 < D) (hl : 0 < L) :
    D * min 1 (2 * D / L) * (if D ≤ p^2 then 1 else 4*p^4 / D^2) ≤ 8*p^4 / L := by
  split
  next h =>
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl.le
    nlinarith [pow_le_pow_left₀ hd.le h 2, sq_nonneg (p^2)]
  next _ =>
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring

end UnitaryQFT.Inverse
