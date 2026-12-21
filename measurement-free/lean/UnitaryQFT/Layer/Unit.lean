import UnitaryQFT.Layer.ScalarError

/-! Scale a block of amplitude 63/64 to within two units of the last binary place of 1/2, then apply one round of amplification. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts


open LinearQFT.Compiler

def cutoff (n : ℕ) := 95 * 2^n / 126

theorem cutoff_lt (n : ℕ) : cutoff n < 2^n := by
  rw [cutoff,Nat.div_lt_iff_lt_mul (by decide : 0 < 126),mul_comm _ 126]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem cutoff_error (n : ℕ) :
    ‖(Sign.estimate n (cutoff n):ℂ)*(63/64)-(2:ℂ)⁻¹‖ ≤ 2/(2:ℝ)^n := by
  have he : cutoff n = Sign.round n (32/63) := by
    have hh : ((32:ℝ)/63+1)*2^n/2 = ((↑(95*2^n:ℕ) : ℝ) / ↑(126:ℕ)) := by
      norm_num
      ring
    rw [Sign.round,hh,Nat.floor_div_natCast,Nat.floor_natCast,cutoff]
  have ha := (Sign.rounded (by norm_num : |(32:ℝ)/63| ≤ 1) n).2
  rw [←he] at ha
  have hx : (Sign.estimate n (cutoff n):ℂ)*(63/64)-(2:ℂ)⁻¹ =
      (↑(Sign.estimate n (cutoff n) - 32/63:ℝ) : ℂ)*(63/64) := by push_cast; ring
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by norm_num : ‖(63/64:ℂ)‖ ≤ 1)).trans ha

theorem Close.unit (hc : Close c ((63/64:ℂ) • X) d) (hi : IsIso X) (f : Pos A ≃ Fin b) (n : ℕ) :
    Close (Inner.normalize f c n (cutoff n)) X (10*(d+2/(2:ℝ)^n)) := by
  have h := hc.scale hi (by norm_num) (Layer.exact (Inner.attenuate_has A (cutoff_lt n)))
  rw [add_zero] at h
  exact (h.change hi (cutoff_error n)).amplify hi f

end Layer

end UnitaryQFT.Preprocessing.Wired
