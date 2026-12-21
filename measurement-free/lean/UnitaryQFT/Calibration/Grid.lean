import UnitaryQFT.Calibration.Algebra

/-! Complex dyadics as pairs of signed numerators. The common
denominator is implicit in each loop. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}

structure Gaussian where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Gaussian

def ofInt (n : ℤ) := Gaussian.mk n 0
def add (z w : Gaussian) := Gaussian.mk (z.re+w.re) (z.im+w.im)
def sub (z w : Gaussian) := Gaussian.mk (z.re-w.re) (z.im-w.im)
def neg (z : Gaussian) := Gaussian.mk (-z.re) (-z.im)
def mul (z w : Gaussian) :=
  Gaussian.mk (z.re*w.re-z.im*w.im) (z.re*w.im+z.im*w.re)
def scale (z : Gaussian) (m : ℕ) := Gaussian.mk (z.re*2^m) (z.im*2^m)
def normSq (z : Gaussian) := z.re*z.re+z.im*z.im

noncomputable def num (z : Gaussian) : ℂ := z.re + z.im * Complex.I
noncomputable def val (z : Gaussian) (m : ℕ) : ℂ := z.num / 2^m

theorem num_re (z : Gaussian) : z.num.re = z.re := by simp [num]
theorem num_im (z : Gaussian) : z.num.im = z.im := by simp [num]

theorem val_re (z : Gaussian) (m : ℕ) : (z.val m).re = z.re / (2:ℝ)^m := by
  rw [val,show (2:ℂ)^m = ↑((2:ℝ)^m) by push_cast; rfl,Complex.div_ofReal_re,num_re]

theorem val_im (z : Gaussian) (m : ℕ) : (z.val m).im = z.im / (2:ℝ)^m := by
  rw [val,show (2:ℂ)^m = ↑((2:ℝ)^m) by push_cast; rfl,Complex.div_ofReal_im,num_im]

theorem val_ofInt (x : ℤ) (m : ℕ) : (ofInt x).val m = x / (2:ℂ)^m := by
  simp [val,ofInt,num]

theorem val_add (z w : Gaussian) (m : ℕ) : (z.add w).val m = z.val m + w.val m := by
  simp only [val,add,num,Int.cast_add]
  ring

theorem val_sub (z w : Gaussian) (m : ℕ) : (z.sub w).val m = z.val m - w.val m := by
  simp only [val,sub,num,Int.cast_sub]
  ring

theorem val_neg (z : Gaussian) (m : ℕ) : z.neg.val m = -z.val m := by
  simp only [val,neg,num,Int.cast_neg]
  ring

theorem val_mul (z w : Gaussian) (m n : ℕ) :
    (z.mul w).val (m+n) = z.val m * w.val n := by
  rw [val,val,val,div_mul_div_comm,pow_add]
  congr 1
  simp only [mul,num,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -(z.im:ℂ)*w.im * Complex.I_sq

theorem val_scale (z : Gaussian) (m n : ℕ) : (z.scale n).val (m+n) = z.val m := by
  simp only [val,scale,num,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  field_simp

theorem norm_sq (z : Gaussian) : ‖z.num‖^2 = z.normSq := by
  rw [Complex.sq_norm,Complex.normSq_apply,num_re,num_im,normSq]
  push_cast; rfl

theorem val_sq (z : Gaussian) (m : ℕ) :
    ‖z.val m‖^2 = (z.normSq:ℝ) / ((2:ℝ)^m)^2 := by
  rw [val,norm_div,norm_pow,Complex.norm_ofNat,div_pow,norm_sq]

def Fits (z : Gaussian) (b : ℕ) := |z.re| ≤ 2^b ∧ |z.im| ≤ 2^b

theorem fits_of_norm {z : Gaussian} (h : ‖z.val m‖ ≤ 2^k) : Fits z (m+k) := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [val_re,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),div_le_iff₀ (by positivity),
    mul_comm,←pow_add] at hr
  rw [val_im,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),div_le_iff₀ (by positivity),
    mul_comm,←pow_add] at hi
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩

end Gaussian
end UnitaryQFT.Preprocessing.Calibration
