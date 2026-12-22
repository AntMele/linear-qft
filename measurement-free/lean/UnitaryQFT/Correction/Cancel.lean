import UnitaryQFT.Correction.Rate

/-! Cancel the mean power before amplification. The error bound uses the contractivity of the signed layer and the inverse circuit. -/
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

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {v : A → ℂ}
  {u w : Circuit A} {a l : ℝ} {μ : ℂ}

theorem cancel (e : Pos A ≃ Fin b) (hv : ∀ x, ‖v x‖ = 1) (hm : ‖μ‖ ≤ 1) (hn : μ ≠ 0)
    (hu : Approx u (fun x => ((3/4:ℂ)*μ^m)*v x) a)
    (hw : Approx w (fun _ => (63/64)/μ^m) l) :
    Approx (seq u w) (fun x => (189/256:ℂ)*v x) (a+l) := by
  have hh : ∀ x, ‖((3/4:ℂ)*μ^m)*v x‖ ≤ 1 := by
    intro x
    rw [norm_mul,hv,mul_one,norm_mul,norm_pow]
    exact mul_le_one₀ (by norm_num) (by positivity) (pow_le_one₀ (norm_nonneg _) hm)
  have he : ∀ x, ((3/4:ℂ)*μ^m)*v x*((63/64)/μ^m) = (189/256:ℂ)*v x := by
    intro x
    field_simp
    ring
  simpa only [he] using hu.mul hw e hh

theorem nonzero {x : ℂ} (h : ‖1-x‖ ≤ 1/(2:ℝ)^(128*p)) (hp : 0 < p) : x ≠ 0 := by
  intro he
  rw [he,sub_zero,norm_one] at h
  exact ((div_lt_one (by positivity : 0 < (2:ℝ)^(128*p))).mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 2)
    (by omega : 128*p ≠ 0))).not_ge h

variable {g : ℕ}

theorem tail (g : ℕ) (hp : 2 ≤ p) (hm : m ≤ 2^p) :
    15 * (tol g p + (12*(m:ℝ)+Select.slots p+1)/2^(2^p) + 2/(2:ℝ)^(2^p)) ≤
      (2:ℝ)^9 * (2^p)^1 * tol g p := by
  have hs := (Sampling.budget hp).limit
  have hu : (m:ℝ) ≤ 2^p := by exact_mod_cast hm
  have hv : (Select.slots p:ℝ) ≤ 2^p := by exact_mod_cast hs
  have he : (1:ℝ)/2^(2^p) ≤ tol g p :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hl := pos g p
  have ht : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  rw [div_eq_mul_one_div (12*_+_+_),div_eq_mul_one_div (2:ℝ),pow_one]
  have hw := mul_le_mul (show 12*(m:ℝ)+Select.slots p+1 ≤ 14*2^p by linarith)
    he (by positivity) (by positivity)
  nlinarith

end Correction

end UnitaryQFT.Preprocessing.Wired
