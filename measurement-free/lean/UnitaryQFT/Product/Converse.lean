import UnitaryQFT.Product.ConverseReal

/-! Converse mixing on complex matrices. The real and imaginary parts
of each rectangular sum have the same discrepancy allowance D.
Taking L so that D·2ᴸ bounds the absolute row and column sums gives
a dimension-independent operator norm bound of 68(L+1)D. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Converse
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : ℝ} {L : ℕ}

private theorem squares (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

private theorem split_row (a x : J → ℂ) :
    ‖∑ j, a j*x j‖^2 ≤
      2*((∑ j,(a j).re*(x j).re)^2 + (∑ j,(a j).im*(x j).im)^2 +
         (∑ j,(a j).re*(x j).im)^2 + (∑ j,(a j).im*(x j).re)^2) := by
  simp only [squares,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    sum_add_distrib,sum_sub_distrib]
  linarith only [sq_nonneg ((∑ j,(a j).re*(x j).re) + ∑ j,(a j).im*(x j).im),
    sq_nonneg ((∑ j,(a j).re*(x j).im) - ∑ j,(a j).im*(x j).re)]

theorem complex_energy (A : I → J → ℂ) (hD : 0 ≤ D)
    (rows : ∀ i, ∑ j, ‖A i j‖ ≤ D*2^L)
    (cols : ∀ j, ∑ i, ‖A i j‖ ≤ D*2^L)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |(∑ i ∈ S, ∑ j ∈ T, A i j).re| ≤ D*√((S.card:ℝ)*T.card) ∧
      |(∑ i ∈ S, ∑ j ∈ T, A i j).im| ≤ D*√((S.card:ℝ)*T.card))
    (x : J → ℂ) :
    ∑ i, ‖∑ j, A i j*x j‖^2 ≤ (68*((L:ℝ)+1)*D)^2 * ∑ j, ‖x j‖^2 := by
  have hr := energy (L := L) (fun i j => (A i j).re) hD
    (fun i => (sum_le_sum (fun j _ => Complex.abs_re_le_norm (A i j))).trans (rows i))
    (fun j => (sum_le_sum (fun i _ => Complex.abs_re_le_norm (A i j))).trans (cols j))
    (fun S T => by simpa only [Complex.re_sum] using (rect S T).1)
  have hi := energy (L := L) (fun i j => (A i j).im) hD
    (fun i => (sum_le_sum (fun j _ => Complex.abs_im_le_norm (A i j))).trans (rows i))
    (fun j => (sum_le_sum (fun i _ => Complex.abs_im_le_norm (A i j))).trans (cols j))
    (fun S T => by simpa only [Complex.im_sum] using (rect S T).2)
  apply (sum_le_sum (fun i _ => split_row (A i) x)).trans
  simp only [← mul_sum,sum_add_distrib,squares]
  have hb := add_le_add (add_le_add (add_le_add (hr (fun j => (x j).re))
    (hi (fun j => (x j).im))) (hr (fun j => (x j).im))) (hi (fun j => (x j).re))
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

end UnitaryQFT.Product.Cyclic.Converse
