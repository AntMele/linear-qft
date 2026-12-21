import UnitaryQFT.Product.ConverseFar

/-! A logarithmic converse mixing bound for arbitrary real rectangular
matrices. The constant does not depend on either dimension. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Converse
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : ℝ} {L : ℕ}

theorem bilinear (A : I → J → ℝ) (hD : 0 ≤ D)
    (rows : ∀ i, ∑ j, |A i j| ≤ D*2^L)
    (cols : ∀ j, ∑ i, |A i j| ≤ D*2^L)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ D*√((S.card:ℝ)*T.card))
    (x : I → ℝ) (y : J → ℝ) :
    ∑ i, ∑ j, x i * (y j * A i j) ≤
      17*((L:ℝ)+1)*D * ((∑ i,x i^2) + ∑ j,y j^2) := by
  have he (i : I) (j : J) : x i * (y j * A i j) =
      close L (x i) (y j) (A i j) + remote L (x i) (y j) (A i j) := by
    rw [remote,add_sub_cancel]
  simp_rw [he,sum_add_distrib]
  apply le_trans (add_le_add ((le_abs_self _).trans (near A hD rect L x y))
    ((le_abs_self _).trans (far A rows cols x y)))
  have hs : 0 ≤ (∑ i,x i^2) + ∑ j,y j^2 := by positivity
  have hh : 8*(2*(L:ℝ)+1)+1 ≤ 17*(L+1:ℝ) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hD) hs)
  exact le_of_eq (by ring)

/-- Test the bilinear estimate against the output, rescaling the
input to get a bound on squared Euclidean norms. -/
theorem energy (A : I → J → ℝ) (hD : 0 ≤ D)
    (rows : ∀ i, ∑ j, |A i j| ≤ D*2^L)
    (cols : ∀ j, ∑ i, |A i j| ≤ D*2^L)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ D*√((S.card:ℝ)*T.card))
    (x : J → ℝ) :
    ∑ i, (∑ j, A i j*x j)^2 ≤ (34*((L:ℝ)+1)*D)^2 * ∑ j, (x j)^2 := by
  let c := 17*((L:ℝ)+1)*D
  let z (i : I) := ∑ j, A i j*x j
  have hu (t : ℝ) : t*(∑ i,z i^2) ≤ c*((∑ i,z i^2) + t^2*∑ j,x j^2) := by
    have hh := bilinear A hD rows cols rect z (fun j => t*x j)
    have he (i : I) : ∑ j, z i * (t*x j * A i j) = t*z i^2 := by
      conv_rhs => rw [sq,← mul_assoc]; arg 2; unfold z
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [he,← mul_sum,mul_pow,← mul_sum] at hh
    exact hh
  rw [show 34*((L:ℝ)+1)*D = 2*c by unfold c; ring]
  change ∑ i,z i^2 ≤ (2*c)^2 * ∑ j,x j^2
  rcases (show 0 ≤ c by unfold c; positivity).eq_or_lt with hc|hc
  · have hh := hu 1
    rw [← hc] at hh ⊢
    simpa using hh
  apply le_of_mul_le_mul_left _ hc
  linarith only [hu (2*c)]

end UnitaryQFT.Product.Cyclic.Converse
