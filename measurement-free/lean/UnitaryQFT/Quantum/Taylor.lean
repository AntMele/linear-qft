import UnitaryQFT.Quantum.ShiftCalibration

/-!
Appendices C and K, Taylor correction in operator norm.

All indices are ordered as in a matrix, with the output first. The coefficient
of a test includes the imaginary unit. A test can involve both the input and
the output, and its two parts act on opposite sides of the same matrix.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]

/-- An entrywise multiplier. -/
def applyEntries (W A : Sq X) : Sq X := Matrix.of fun y x => W y x * A y x

/-- Each term is an input test, an output test and a complex coefficient. -/
structure Tests (X D : Type) where
  input : D → X → ℂ
  output : D → X → ℂ
  coeff : D → ℂ
  input_bound : ∀ i x, ‖input i x‖ ≤ 1
  output_bound : ∀ i y, ‖output i y‖ ≤ 1

/-- The multiplier inside the exponential, including the factor i. -/
def Tests.generator (T : Tests X D) : Sq X :=
  Matrix.of fun y x => ∑ i, T.coeff i * T.output i y * T.input i x

/-- A monomial in the expansion has a single copy of A, regardless of the degree. -/
def Tests.monomial (T : Tests X D) (A : Sq X) {k : ℕ} (f : Fin k → D) : Sq X :=
  (∏ j, T.coeff (f j)) •
    (diagonal (fun y => ∏ j, T.output (f j) y) * A * diagonal (fun x => ∏ j, T.input (f j) x))

/-- The expansion into all sequences of k tests is exact. -/
theorem Tests.monomial_sum (T : Tests X D) (A : Sq X) (k : ℕ) (y x : X) :
    (∑ f : Fin k → D, T.monomial A f) y x = T.generator y x ^ k * A y x := by
  have rep (f : Fin k → D) :
      T.monomial A f y x = (∏ j, T.coeff (f j) * T.output (f j) y * T.input (f j) x) * A y x := by
    simp only [monomial, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      prod_mul_distrib]
    ring
  simp only [Matrix.sum_apply, rep, ← sum_mul]
  let w (_ : Fin k) (i : D) := T.coeff i * T.output i y * T.input i x
  rw [← Fintype.prod_sum w]
  simp [w, generator]

theorem mask_norm {v : X → ℂ} (hv : ∀ x, ‖v x‖ ≤ 1) : ‖diagonal v‖ ≤ 1 := by
  have hn := diagonal_near (f := v) (g := fun _ => 0) zero_le_one
    (fun i => by simpa using hv i)
  simpa only [diagonal_zero, sub_zero] using
    (operator_error_iff _ _ zero_le_one).mp hn

theorem Tests.generator_norm (T : Tests X D) (A : Sq X) :
    ‖applyEntries T.generator A‖ ≤ (∑ i, ‖T.coeff i‖) * ‖A‖ := by
  have repr : applyEntries T.generator A =
      ∑ i, T.coeff i • (diagonal (T.output i) * A * diagonal (T.input i)) := by
    ext y x
    simp only [applyEntries, generator, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [repr, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (mask_norm (T.input_bound i))).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (mask_norm (T.output_bound i)))

/-- The kth Taylor coefficient, as a matrix. -/
def term (W A : Sq X) (k : ℕ) : Sq X :=
  Matrix.of fun y x => ((↑k.factorial : ℂ)⁻¹ * W y x ^ k) * A y x

/-- The exact correction without truncation. -/
def correct (W A : Sq X) : Sq X := Matrix.of fun y x => Complex.exp (W y x) * A y x

omit [Fintype X] [DecidableEq X] in
theorem term_sum (W A : Sq X) : HasSum (term W A) (correct W A) := by
  unfold HasSum
  refine tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr fun x => ?_
  simp only [Matrix.sum_apply, term, correct, Matrix.of_apply, Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (W y x)).mul_right (A y x)

theorem term_norm {W A : Sq X} {η : ℝ} (hA : ‖A‖ ≤ 1)
    (bound : ∀ M, ‖applyEntries W M‖ ≤ η * ‖M‖) (hη : 0 ≤ η) (k : ℕ) :
    ‖term W A k‖ ≤ η ^ k := by
  let power (j : ℕ) : Sq X := Matrix.of fun y x => W y x ^ j * A y x
  have hp (j : ℕ) : ‖power j‖ ≤ η ^ j := by
    induction j with
    | zero =>
      have he : power 0 = A := by ext; simp [power]
      simpa only [he, pow_zero] using hA
    | succ j ih =>
      have he : power (j+1) = applyEntries W (power j) := by
        ext; simp only [power, Matrix.of_apply, applyEntries, pow_succ']; ring
      rw [he, pow_succ']
      exact (bound _).trans (mul_le_mul_of_nonneg_left ih hη)
  have he : term W A k = (↑k.factorial : ℂ)⁻¹ • power k := by
    ext; simp [term, power, mul_assoc]
  rw [he, norm_smul, norm_inv, Complex.norm_natCast]
  have hfac : (1 : ℝ) ≤ k.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hfac)).trans (hp k)

/-- Appendix C. The geometric tail bounds the operator norm directly. -/
theorem remainder {W A : Sq X} {η : ℝ} (hA : ‖A‖ ≤ 1)
    (bound : ∀ M, ‖applyEntries W M‖ ≤ η * ‖M‖) (hη : 0 ≤ η) (small : η ≤ 1 / 2) (d : ℕ) :
    ‖correct W A - ∑ k ∈ range (d+1), term W A k‖ ≤ 2 * η ^ (d+1) := by
  have hs := (hasSum_nat_add_iff' (d+1)).mpr (term_sum W A)
  have hg := (hasSum_geometric_of_lt_one hη (by linarith)).mul_right (η ^ (d+1))
  refine (hs.norm_le_of_bounded hg ?_).trans ?_
  · intro j
    rw [← pow_add]
    exact term_norm hA bound hη _
  · exact mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by positivity)

end UnitaryQFT.Taylor
