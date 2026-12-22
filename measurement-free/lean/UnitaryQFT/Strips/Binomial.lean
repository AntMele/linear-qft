import UnitaryQFT.Recenter.Root
import UnitaryQFT.Fourier.Kernel
import UnitaryQFT.Layer.Generate

/-! A binomial expansion of a weak product phase. It replaces the factorials of Appendix L by strictly ordered points in a rectangle. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}



noncomputable section

/-- A unit step in the exponent, rescaled by the number of grid points. -/
def step (k h : ℕ) : ℂ := (2:ℂ)^k * (χ (1 : Word (k+h)) - 1)

/-- The probability that j independent grid points lie in a subset of size n,
    in strictly increasing order. -/
def mass (k n j : ℕ) : ℂ := (n.choose j : ℂ) / ((2:ℂ)^k)^j

def term (k n : ℕ) (z : ℂ) (j : ℕ) := z^j * mass k n j

def low (k n : ℕ) (z : ℂ) (d : ℕ) := ∑ j ∈ range d, term k n z j

def full (k n : ℕ) (z : ℂ) := low k n z (n+1)

theorem mass_bound (hn : n ≤ 2^k) (j : ℕ) : ‖mass k n j‖ ≤ 1 := by
  rw [mass,norm_div,norm_pow,norm_pow,Complex.norm_ofNat,Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_left hn j)

theorem term_le (hn : n ≤ 2^k) (z : ℂ) (j : ℕ) :
    ‖term k n z j‖ ≤ ‖z‖^j := by
  rw [term,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (mass_bound hn _)

theorem full_eq (k n : ℕ) (z : ℂ) : full k n z = (1+z/2^k)^n := by
  unfold full low
  rw [add_comm (1:ℂ),add_pow]
  apply sum_congr rfl
  intro i _
  rw [term,mass,div_pow,one_pow,mul_one]; ring

theorem phase_eq (k n h : ℕ) :
    full k n (step k h) = χ (n : Word (k+h)) := by
  rw [full_eq,step,mul_div_cancel_left₀ _ (by exact pow_ne_zero _ (by norm_num)),add_sub_cancel,
      ←Nat.cast_one,χ_nat,χ_nat,Nat.cast_one,←turn_pow,mul_one_div]

theorem grid (x : Word s) (y : Word t) :
    x.val*y.val ≤ 2^(s+t) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ZMod.val_lt x).le (ZMod.val_lt y).le

theorem product (h : ℕ) (x : Word s) (y : Word t) :
    full (s+t) (x.val*y.val) (step (s+t) h) =
    turn ((x.val:ℝ)*y.val/2^(s+t+h)) := by
  rw [phase_eq,χ_nat,Nat.cast_mul]

theorem step_bound (k : ℕ) (hh : 3 ≤ h) :
    ‖step k h‖ ≤ 16 / (2:ℝ)^h := by
  let θ := 2 * π * (1/2^(k+h) : ℝ)
  have he : θ ≤ 8 / 2^(k+h) := by
    unfold θ
    rw [mul_one_div]
    gcongr; linarith [Real.pi_lt_four]
  have hl : θ ≤ 1 := he.trans ((div_le_iff₀ (by positivity)).mpr
    (by norm_num; exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) (by omega))))
  have ht : ‖(θ:ℂ)*Complex.I‖ = θ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos]
    unfold θ;positivity
  have ht' : χ (1 : Word (k+h)) = Complex.exp (θ*Complex.I) := by
    rw [←Nat.cast_one,χ_nat,Nat.cast_one,turn,phase]
  have hb := Complex.norm_exp_sub_one_le (ht.trans_le hl)
  rw [ht] at hb
  rw [step,ht',norm_mul,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he
    (by norm_num))) (by positivity)).trans_eq ?_
  rw [pow_add]; field_simp; ring

end

end Strips

end UnitaryQFT.Preprocessing.Wired
