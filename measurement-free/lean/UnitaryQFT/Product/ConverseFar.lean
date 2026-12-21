import UnitaryQFT.Product.ConverseNear

/-! A pair outside the band of width L has one entry at most 2⁻ᴸ
times the other. We sum these terms using the absolute row and
column bounds. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Converse
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : ℝ} {L : ℕ}

theorem distinct_levels {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : level u + L < level v) : |u| * (2:ℝ)^L ≤ |v| := by
  calc
    _ ≤ 2^level u*2*(2:ℝ)^L :=
      mul_le_mul_of_nonneg_right (limits hu).2.le (by positivity)
    _ = (2:ℝ)^(level u + 1 + (L:ℤ)) := by
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        zpow_one,zpow_natCast]
    _ ≤ (2:ℝ)^level v := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ _ := (limits hv).1

def remote (L : ℕ) (u v z : ℝ) := u*(v*z) - close L u v z

theorem remote_pair (L : ℕ) (u v z : ℝ) :
    |remote L u v z| * (2:ℝ)^L ≤ u^2*|z| + v^2*|z| := by
  unfold remote close
  by_cases hw : window L (level u) (level v)
  · rw [if_pos hw,sub_self,abs_zero,zero_mul]
    positivity
  rw [if_neg hw,sub_zero,abs_mul,abs_mul]
  have hx : |u| * |v| * (2:ℝ)^L ≤ u^2 + v^2 := by
    by_cases hu : u = 0
    · simp [hu,sq_nonneg]
    by_cases hv : v = 0
    · simp [hv,sq_nonneg]
    rcases (show level u + L < level v ∨ level v + L < level u by unfold window at hw; omega) with h|h
    · have he := mul_le_mul_of_nonneg_left (distinct_levels hu hv h) (abs_nonneg v)
      rw [← sq, sq_abs] at he
      nlinarith only [he,sq_nonneg u]
    · have he := mul_le_mul_of_nonneg_left (distinct_levels hv hu h) (abs_nonneg u)
      rw [← sq, sq_abs] at he
      nlinarith only [he,sq_nonneg v]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hx (abs_nonneg z)).trans (le_of_eq (by ring)))

theorem far (A : I → J → ℝ)
    (rows : ∀ i, ∑ j, |A i j| ≤ D*2^L)
    (cols : ∀ j, ∑ i, |A i j| ≤ D*2^L)
    (x : I → ℝ) (y : J → ℝ) :
    |∑ i, ∑ j, remote L (x i) (y j) (A i j)| ≤
      D * ((∑ i,x i^2) + ∑ j,y j^2) := by
  have bound : |∑ i, ∑ j, remote L (x i) (y j) (A i j)| ≤
      ∑ i, ∑ j, |remote L (x i) (y j) (A i j)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
  apply bound.trans
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^L)
  simp_rw [sum_mul]
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    remote_pair L (x i) (y j) (A i j))))
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i j => y j ^ 2 * |A i j|)]
  apply le_trans (b := (∑ i, x i ^ 2 * (D*2^L)) + ∑ j, y j ^ 2 * (D*2^L))
  · apply add_le_add
    · exact sum_le_sum fun i _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (rows i) (sq_nonneg _)
    · exact sum_le_sum fun j _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cols j) (sq_nonneg _)
  rw [← sum_mul,← sum_mul]
  exact le_of_eq (by ring)

end UnitaryQFT.Product.Cyclic.Converse
