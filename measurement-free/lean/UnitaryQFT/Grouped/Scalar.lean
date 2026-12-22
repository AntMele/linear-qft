import UnitaryQFT.Grouped.Envelope

/-! A single Taylor polynomial uses one p-bit exponent. We bound both the polynomial and the exact exponential before multiplying over the groups. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Grouped

open Multiplicity
variable {p g k m K j : ℕ}

noncomputable section


def angle : ℂ := ↑(Real.pi/4)
def poly (p : ℕ) (u : ℂ) := ∑ j ∈ range (2^p), u^j/(↑j.factorial:ℂ)

theorem angle_le : ‖angle‖ ≤ 1 := by
  rw [angle,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith [Real.pi_lt_four]

theorem scaled_le {z : Fin g → ℂ} (h : Small p z) (i : Fin g) :
    ‖angle * z i‖ ≤ 1/(2:ℝ)^(28*p) := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (angle_le.trans (one_le_pow₀ (by norm_num))) (norm_nonneg _)).trans (h i)

theorem exp_le (hp : 2 ≤ p) {u : ℂ} (hu : ‖u‖ ≤ 1/(2:ℝ)^(28*p)) :
    ‖Complex.exp u‖ ≤ 1+extra p := by
  have hh := hu.trans (half hp)
  refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_bound_div_one_sub_of_interval
    (norm_nonneg u) (by linarith)).trans ?_)
  refine le_trans (b := 1+2*‖u‖) ?_ ?_
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg u]
  · unfold extra
    rw [one_div] at hu
    rw [div_eq_mul_inv]
    linarith [norm_nonneg u]

theorem poly_le (hp : 2 ≤ p) {u : ℂ} (hu : ‖u‖ ≤ 1/(2:ℝ)^(28*p)) :
    ‖poly p u‖ ≤ 1+extra p := by
  have hh := geometric hp (norm_nonneg u) hu
  rw [Series.Parts.word_sum (fun i => ‖u‖^i)] at hh
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hh)
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))

theorem scalar_error (hp : 2 ≤ p) {z : Fin g → ℂ} (h : Small p z) (i : Fin g) :
    ‖poly p (angle*z i) - Complex.exp (angle*z i)‖ ≤ 2/(2:ℝ)^(64*2^p) := by
  let u := angle*z i
  have hu : ‖u‖ ≤ 1/(2:ℝ)^(28*p) := scaled_le h i
  have hv : ‖u‖ ≤ 1/(2:ℝ)^64 := by
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 64 ≤ 64*p by omega) : (2:ℝ)^64 ≤ 2^(64*p)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hn : ‖u‖ ≤ ‖z i‖ := by
      rw [show u = angle*z i from rfl,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) angle_le
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans
      ((h i).trans ((half hp).trans (by norm_num)))
  have hh : ‖u‖ / (↑(2^p).succ:ℝ) ≤ 1/2 :=
    (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos _))).trans (hu.trans (half hp))
  rw [poly,norm_sub_rev]
  refine (Complex.exp_bound' hh).trans ?_
  have hi : 1 ≤ (↑(2^p).factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_right ((div_le_self (by positivity) hi).trans
    (pow_le_pow_left₀ (norm_nonneg _) hv _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [div_pow,one_pow,←pow_mul,div_mul_eq_mul_div,one_mul]

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
