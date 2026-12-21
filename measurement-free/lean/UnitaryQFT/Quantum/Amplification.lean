import LinearQFT.Quantum.Standard
import LinearQFT.Quantum.Gram

/-!
Section II and Appendix A. The ambient basis B includes every auxiliary
register. The isometry J embeds a state on A with these registers initialized.
All matrix norms in this file are Euclidean operator norms.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [Fintype B]

/-- The block with the auxiliary registers initialized and returned to zero. -/
def zeroBlock (J : Op A B) (U : Sq B) : Sq A := Jᴴ * U * J

variable [DecidableEq A] [DecidableEq B]
variable {J : Op A B} {U : Sq B} {V : Sq A}

omit [DecidableEq B] in
theorem iso_op_le (hJ : IsIso J) : ‖J‖ ≤ 1 :=
  (op_norm_iff J zero_le_one).mp hJ.op

theorem zeroBlock_contract (hJ : IsIso J) (hU : IsIso U) :
    ‖zeroBlock J U‖ ≤ 1 := by
  rw [zeroBlock, Matrix.mul_assoc]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_one₀ (iso_op_le hJ) (norm_nonneg _) (iso_op_le (hU.mul hJ))

omit [DecidableEq B] in
/-- The estimate concerns the entire output, including leakage out of J. -/
theorem joint_sq_le (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V) :
    ‖U * J - J * V‖ ^ 2 ≤ 2 * ‖zeroBlock J U - V‖ := by
  let D := Vᴴ * (V - zeroBlock J U)
  have gram : (U * J - J * V)ᴴ * (U * J - J * V) = D + Dᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        (hU.mul hJ).gram, (hJ.mul hV).gram]
    unfold D
    rw [Matrix.mul_sub, hV.gram]
    simp only [zeroBlock, conjTranspose_sub, conjTranspose_mul, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    abel
  have bound : ‖D‖ ≤ ‖zeroBlock J U - V‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (iso_op_le hV)
  calc
    _ = ‖D + Dᴴ‖ := by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, gram]
    _ ≤ ‖D‖ + ‖Dᴴ‖ := norm_add_le _ _
    _ ≤ _ := by rw [Matrix.l2_opNorm_conjTranspose, two_mul]; exact add_le_add bound bound

/-- Flip the phase on the initialized subspace. -/
def flipZero (J : Op A B) : Sq B := 1 - (2 : ℂ) • (J * Jᴴ)

/-- One step of oblivious amplitude amplification, including the global sign. -/
def amplify (J : Op A B) (U : Sq B) : Sq B :=
  -(U * flipZero J * Uᴴ * flipZero J * U)

theorem flipZero_iso (hJ : IsIso J) : IsIso (flipZero J) := by
  have proj : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ.gram, Matrix.one_mul]
  apply isIso_gram
  rw [flipZero, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_ofNat,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, proj]
  module

theorem amplify_iso (hJ : IsIso J) (hU : IsIso U) : IsIso (amplify J U) := by
  have hU' : IsIso Uᴴ := by
    apply isIso_gram
    rw [conjTranspose_conjTranspose]
    exact Matrix.mul_eq_one_comm.mp hU.gram
  have hR := flipZero_iso hJ
  apply isIso_gram
  rw [amplify, conjTranspose_neg, neg_mul_neg]
  exact ((((hU.mul hR).mul hU').mul hR).mul hU).gram

/-- Expand the two reflections before compressing to the initialized subspace. -/
theorem amplify_cubic (hJ : IsIso J) (hU : IsIso U) :
    zeroBlock J (amplify J U) =
      (3 : ℂ) • zeroBlock J U -
      (4 : ℂ) • (zeroBlock J U * (zeroBlock J U)ᴴ * zeroBlock J U) := by
  let P := J * Jᴴ
  have cancel (W : Sq B) : U * (Uᴴ * W) = W := by
    rw [← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hU.gram, Matrix.one_mul]
  have expand : amplify J U =
      -U + (2 : ℂ) • (U * P) + (2 : ℂ) • (P * U) - (4 : ℂ) • (U * P * Uᴴ * P * U) := by
    simp only [amplify, flipZero, P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hU.gram, cancel]
    module
  have hP : P * J = J := by rw [show P = J * Jᴴ from rfl, Matrix.mul_assoc, hJ.gram, Matrix.mul_one]
  have hP' : Jᴴ * P = Jᴴ := by rw [show P = J * Jᴴ from rfl, ← Matrix.mul_assoc, hJ.gram, Matrix.one_mul]
  have hP'' : Jᴴ * (P * U) = Jᴴ * U := by rw [← Matrix.mul_assoc, hP']
  rw [expand]
  simp only [zeroBlock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, hP'']
  rw [← Matrix.mul_assoc Jᴴ U P, Matrix.mul_assoc (Jᴴ * U) P J, hP]
  simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  module

/-- The noncommutative cubic induced by one amplification step. -/
def cubic (X : Sq A) : Sq A := (3 : ℂ) • X - (4 : ℂ) • (X * Xᴴ * X)

omit [DecidableEq B] in
theorem cubic_half (hV : IsIso V) : cubic ((2 : ℂ)⁻¹ • V) = V := by
  simp only [cubic, conjTranspose_smul, star_inv₀, star_ofNat,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hV.gram, Matrix.mul_one]
  module

omit [DecidableEq B] in
theorem cubic_error {X Y : Sq A} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1 / 2) :
    ‖cubic X - cubic Y‖ ≤ 10 * ‖X - Y‖ := by
  have tr (M N P : Sq A) : ‖M * N * P‖ ≤ ‖M‖ * ‖N‖ * ‖P‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have replace : ‖X * Xᴴ * X - Y * Yᴴ * Y‖ ≤ (7 / 4) * ‖X - Y‖ := by
    calc
      _ = ‖(X - Y) * Xᴴ * X + Y * (X - Y)ᴴ * X + Y * Yᴴ * (X - Y)‖ := by
        congr 1
        simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
      _ ≤ ‖X - Y‖ * ‖Xᴴ‖ * ‖X‖ + ‖Y‖ * ‖(X - Y)ᴴ‖ * ‖X‖ +
            ‖Y‖ * ‖Yᴴ‖ * ‖X - Y‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (tr ..) (tr ..))) (tr ..))
      _ ≤ ‖X - Y‖ * 1 * 1 + (1 / 2) * ‖X - Y‖ * 1 + (1 / 2) * (1 / 2) * ‖X - Y‖ := by
        simp only [Matrix.l2_opNorm_conjTranspose]
        gcongr
      _ = _ := by ring
  calc
    _ = ‖(3 : ℂ) • (X - Y) - (4 : ℂ) • (X * Xᴴ * X - Y * Yᴴ * Y)‖ := by
      congr 1
      simp only [cubic, smul_sub]
      abel
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      norm_num [norm_smul]
      linarith

/-- Appendix A, first three inequalities for the amplified joint error. -/
theorem amplify_bound (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V) :
    ‖amplify J U * J - J * V‖ ^ 2 ≤ 20 * ‖zeroBlock J U - (2 : ℂ)⁻¹ • V‖ := by
  have hY : ‖(2 : ℂ)⁻¹ • V‖ ≤ 1 / 2 := by
    norm_num [norm_smul]
    linarith [iso_op_le hV]
  calc
    _ ≤ 2 * ‖zeroBlock J (amplify J U) - V‖ := joint_sq_le hJ (amplify_iso hJ hU) hV
    _ = 2 * ‖cubic (zeroBlock J U) - cubic ((2 : ℂ)⁻¹ • V)‖ := by
      rw [amplify_cubic hJ hU, cubic_half hV]; rfl
    _ ≤ _ := by linarith [cubic_error (zeroBlock_contract hJ hU) hY]

omit [DecidableEq B] in
/-- Appendix A, last inequality. A separate register multiplies [U] by h. -/
theorem amplify_scaled_bound {C : Type} [Fintype C] [DecidableEq C]
    {K : Op A C} {W : Sq C} {z h : ℂ} {δ : ℝ} (hK : IsIso K) (hW : IsIso W)
    (hV : IsIso V) (scaled : zeroBlock K W = h • zeroBlock J U)
    (err : ‖zeroBlock J U - z • V‖ ≤ δ) :
    ‖amplify K W * K - K * V‖ ^ 2 ≤ 20 * (‖h‖ * δ + ‖h * z - (2 : ℂ)⁻¹‖) := by
  refine (amplify_bound hK hW hV).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [scaled]
  calc
    _ = ‖h • (zeroBlock J U - z • V) + (h * z - (2 : ℂ)⁻¹) • V‖ := by
      rw [smul_sub, smul_smul, sub_smul, sub_add_sub_cancel]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left err (norm_nonneg _))
        (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hV))

end UnitaryQFT
