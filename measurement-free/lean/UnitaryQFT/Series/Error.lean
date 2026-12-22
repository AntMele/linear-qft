import UnitaryQFT.Series.Polynomial

/-! After averaging, the two errors come from rounding the sampled weights and truncating the exponential. Both estimates hold for each input pair. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}

namespace Parts
variable (p : Parts A t)


theorem angle_le (h : p.Enough s m d) (x : A) : ‖p.argument x‖ ≤ 1/(2:ℝ)^d := by
  obtain ⟨hl,hu⟩ := p.bound h x
  rw [argument,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2*π ≤ 8) hl).trans hu

theorem remainder (h : p.Enough s m d) (x : A) :
    ‖(∑ j ∈ range (2^m+1), (p.argument x)^j/j.factorial)/2 - turn (p.value x)/2‖ ≤
      1/(2:ℝ)^(4*s) := by
  let z := p.argument x
  have he : ‖z‖ ≤ 1/(2:ℝ)^d := p.angle_le h x
  have hh : ‖z‖ / (↑(2^m+1).succ:ℝ) ≤ 1/2 := by
    refine (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos _))).trans (he.trans ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d from h.positive))
  rw [←sub_div,norm_div,Complex.norm_ofNat,norm_sub_rev]
  have ha := Complex.exp_bound' hh
  refine (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hi : 1 ≤ (↑(2^m+1).factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (div_le_self (by positivity) hi).trans ((pow_le_pow_left₀ (norm_nonneg _) he _).trans ?_)
  rw [div_pow,one_pow,←pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (h.precision.trans (Nat.mul_le_mul_left d (Nat.le_succ _))))

theorem accuracy (h : p.Enough s m d) (x : A) :
    ‖p.outcome s m x - turn (p.value x)/2‖ ≤ 2/(2:ℝ)^(4*s) := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (p.polynomial_error h x) (p.remainder h x)).trans_eq (by ring))

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
