import UnitaryQFT.Correction.Threshold

/-! We allow polynomially many uses of an exponentially accurate circuit by reducing the exponent by a fixed factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Correction

open Inner Encoder Arguments Pivots Calibration Payloads Compact
open Filter Product.Cyclic.Fixed LinearQFT.Compiler
variable {c : Machine} {z : Setup} {p q s n C j b m d : ℕ}

noncomputable def tol (g p : ℕ) := 1/(2:ℝ)^(2^p/g)

theorem pos (g p : ℕ) : 0 < tol g p := by unfold tol; positivity

theorem mono {g l : ℕ} (hg : 0 < g) (h : g ≤ l) (p : ℕ) : tol g p ≤ tol l p :=
  one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_left h hg))

theorem spare (g k d : ℕ) (hg : 0 < g) :
    ∀ᶠ p in atTop, 2^p/(2*g)+(k+d*p) ≤ 2^p/g := by
  filter_upwards [Select.growth ((k+d)*(2*g))] with p hp
  have ht : (k+d*p)*(2*g) ≤ 2^p := by
    refine le_trans ?_ hp.le
    rw [mul_right_comm (k+d)]
    refine Nat.mul_le_mul_right _ (le_trans ?_
      (Nat.mul_le_mul_left (k+d) (Nat.le_self_pow (by decide : 16 ≠ 0) (p+2))))
    rw [add_mul]
    nlinarith
  have ht' := (Nat.le_div_iff_mul_le (by omega : 0 < 2*g)).mpr ht
  have hh : 2^p/(2*g) = 2^p/g/2 := by rw [Nat.div_div_eq_div_mul, mul_comm 2 g]
  omega

theorem absorb (g k d : ℕ) (hg : 0 < g) :
    ∀ᶠ p in atTop, (2:ℝ)^k * (2^p)^d * tol g p ≤ tol (2*g) p := by
  filter_upwards [spare g k d hg] with p h
  rw [tol,tol,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ←pow_mul,←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm p d]
  omega

end Correction

end UnitaryQFT.Preprocessing.Wired
