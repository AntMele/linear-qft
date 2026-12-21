import UnitaryQFT.Synthesis.LabelWords

/-! The correct-label probabilities control the joint erasure error
whenever the overlap of the two isometries is diagonal. -/

noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT Matrix
open scoped Matrix.Norms.L2Operator

theorem label_gram {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X Y : Op A B} (hx : IsIso X) (hy : IsIso Y) :
    ‖X - Y‖ ^ 2 ≤ 2 * ‖(1 : Sq A) - Yᴴ * X‖ := by
  let D := (1 : Sq A) - Yᴴ * X
  have he : (X-Y)ᴴ * (X-Y) = D + Dᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hx.gram, hy.gram]
    simp only [D, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
    abel
  calc
    _ = ‖D + Dᴴ‖ := by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, he]
    _ ≤ ‖D‖ + ‖Dᴴ‖ := norm_add_le _ _
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, two_mul]

theorem probability_gram {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (hp : ∀ i, |1 - p i| ≤ δ) :
    ‖(1 : Sq A) - Matrix.diagonal (fun i => (p i : ℂ))‖ ≤ δ := by
  rw [← Matrix.diagonal_one]
  apply (operator_error_iff _ _ hd).mp
  apply diagonal_near hd
  intro i
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hp i

end UnitaryQFT.Twirl
