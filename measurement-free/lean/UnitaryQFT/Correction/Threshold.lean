import UnitaryQFT.Outer.Input
import UnitaryQFT.Slot.Build

/-! The two samplers contribute factors 3/4 and 63/64. A fixed rational comparison brings their product to one half before amplification. -/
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

def cut (n : ℕ) := 317 * 2^n / 378

theorem cut_lt (n : ℕ) : cut n < 2^n := by
  rw [cut,Nat.div_lt_iff_lt_mul (by decide : 0 < 378),mul_comm _ 378]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem cut_eq (n : ℕ) : cut n = Sign.round n (128/189) := by
  have he : ((128:ℝ)/189+1)*2^n/2 = ((↑(317*2^n:ℕ) : ℝ) / ↑(378:ℕ)) := by
    norm_num
    ring
  rw [Sign.round,he,Nat.floor_div_natCast,Nat.floor_natCast,cut]

theorem cut_norm (n : ℕ) : |Sign.estimate n (cut n)| ≤ 1 := by
  have h : (cut n:ℝ) ≤ 2^n := by exact_mod_cast (cut_lt n).le
  rw [Sign.estimate,abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (cut n)]

theorem cut_error (n : ℕ) :
    ‖(Sign.estimate n (cut n):ℂ)*(189/256)-1/2‖ ≤ 2/(2:ℝ)^n := by
  have ha := (Sign.rounded (by norm_num : |(128:ℝ)/189| ≤ 1) n).2
  rw [←cut_eq] at ha
  have he : (Sign.estimate n (cut n):ℂ)*(189/256)-1/2 =
      (↑(Sign.estimate n (cut n) - 128/189:ℝ) : ℂ)*(189/256) := by push_cast;ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by norm_num : ‖(189/256:ℂ)‖ ≤ 1)).trans ha

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {v : A → ℂ}
  {u : Circuit A} {a : ℝ}

theorem amplify_half (e : Pos A ≃ Fin b) (hv : ∀ x, ‖v x‖ = 1)
    (hu : Approx u (fun x => (189/256:ℂ)*v x) a) (n : ℕ) :
    Approx (Inner.normalize e u n (cut n)) v (15*(a+2/(2:ℝ)^n)) :=
  normalize_has hv hu e (cut_lt n) (cut_norm n) (by norm_num) (cut_error n)

end Correction

end UnitaryQFT.Preprocessing.Wired
