import UnitaryQFT.SeedMaker.Count

/-! A trace test suffices to bound the maximum diagonal error. Every individual deficit is nonnegative, so it is bounded by the sum of all deficits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}

open Bootstrap Search
variable {f : Family}

open Calibration Exact
variable {A : Data s}


theorem difference {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u-1‖^2 ≤ 2*(1-u.re) := by
  have hh : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hh ⊢
  nlinarith

theorem deficits (hs : 3 ≤ s) (A : Data s) (d : ℕ) :
    ∑ x, ∑ y, (1-(Calibration.residual A d (x,y)).re) =
      ((2:ℝ)^s)^2 * (1-(Calibration.eval (collect A) (d+2*s)).re) := by
  rw [mean_eq hs,coefficient_zero,
    show ((2:ℂ)^s)^2 = (((2:ℝ)^s)^2 : ℝ) by push_cast;rfl,
    Complex.div_ofReal_re]
  simp only [Complex.re_sum,sum_sub_distrib,sum_const,card_univ,card_word,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  field_simp

set_option maxHeartbeats 600000 in
theorem per_entry (hs : 3 ≤ s) (h : Stable A d) (x y : Word s) :
    ‖Exact.value A d x y - χ (x*y)‖^2 ≤
      2*((2:ℝ)^s)^2*(1-(Calibration.eval (collect A) (d+2*s)).re) := by
  have hn (i j : Word s) : 0 ≤ 1-(Calibration.residual A d (i,j)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (residual_norm h _))
  calc
    _ = ‖Calibration.residual A d (x,y)-1‖^2 := by rw [residual_error]
    _ ≤ 2*(1-(Calibration.residual A d (x,y)).re) := difference (residual_norm h _)
    _ ≤ 2*∑ i, ∑ j, (1-(Calibration.residual A d (i,j)).re) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (single_le_sum (f:=fun j => 1-(Calibration.residual A d (x,j)).re)
        (fun z _ => hn x z) (mem_univ y)).trans
        (single_le_sum (f:=fun i => ∑ j, (1-(Calibration.residual A d (i,j)).re))
          (fun i _ => sum_nonneg (fun j _ => hn i j)) (mem_univ x))
    _ = _ := by rw [deficits hs,mul_assoc]

theorem precise (hs : 3 ≤ s) (h : Stable A d)
    (he : 1-(Calibration.eval (collect A) (d+2*s)).re ≤ 3/(2:ℝ)^accuracy s)
    (x y : Word s) : ‖Exact.value A d x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s := by
  have hb : ‖Exact.value A d x y - χ (x*y)‖^2 ≤ (1/(2:ℝ)^s)^2 := by
    refine (per_entry hs h x y).trans ?_
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*((2:ℝ)^s)^2)).trans
    rw [accuracy,pow_add,mul_comm 4 s,pow_mul]
    field_simp
    linarith
  exact le_of_sq_le_sq hb (by positivity)

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
