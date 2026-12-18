import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LinearQFT.Quantum.Composition

/-!
The paper uses a **positive** exponential. We work with Mathlib's standard
additive character directly, since its bundled DFT has the opposite sign.
One turn is 2π radians. A width of zero is allowed (the one-element group).
-/

noncomputable section
namespace LinearQFT
open Finset AddChar
open scoped Real ComplexConjugate

abbrev Word (p : ℕ) := ZMod (2 ^ p)
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
def turn (x : ℝ) : ℂ := phase (2 * π * x)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
@[simp] theorem phase_re (x : ℝ) : (phase x).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re x

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_sub_sq (x : ℝ) : ‖phase x - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, norm_phase]
  simp
  ring

theorem phase_small (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  apply le_of_sq_le_sq _ (abs_nonneg x)
  rw [phase_sub_sq, sq_abs]
  have h := Real.cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (x / 2), Real.sin_sq_le_sq (x := x / 2)]

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ |x - y| := by
  rw [show phase x - phase y = (phase (x-y) - 1) * phase y by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel], norm_mul, norm_phase, mul_one]
  exact phase_small _

@[simp] theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := norm_phase _
@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]
theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn, mul_add, phase_add]; rfl

theorem turn_small (x : ℝ) : ‖turn x - 1‖ ≤ 2 * π * |x| := by
  simpa only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    using phase_small (2 * π * x)

variable {p : ℕ}

abbrev χ (x : Word p) : ℂ := ZMod.stdAddChar x

@[simp] theorem χ_zero : χ (0 : Word p) = 1 := map_zero_eq_one _
@[simp] theorem norm_χ (x : Word p) : ‖χ x‖ = 1 := Circle.norm_coe _
theorem χ_add (x y : Word p) : χ (x+y) = χ x * χ y := map_add_eq_mul _ _ _
theorem χ_neg (x : Word p) : χ (-x) = conj (χ x) := map_neg_eq_conj _ _
theorem χ_sub (x y : Word p) : χ (x-y) = χ x * conj (χ y) := by
  rw [sub_eq_add_neg, χ_add, χ_neg]

theorem χ_nat (p a : ℕ) : χ (a : Word p) = turn (a / (2:ℝ)^p) := by
  rw [χ, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, turn, phase]
  push_cast
  ring_nf

theorem χ_turn (x : Word p) : χ x = turn (x.val / (2:ℝ)^p) := by
  rw [← χ_nat, ZMod.natCast_zmod_val]

theorem χ_orth (t : Word p) :
    ∑ i : Word p, χ (t * i) = if t = 0 then (2:ℂ)^p else 0 := by
  split_ifs with h
  · simp [h, Word, ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2^p) h)

theorem χ_orth' (t : Word p) :
    ∑ i : Word p, χ (i * t) = if t = 0 then (2:ℂ)^p else 0 := by
  simpa only [mul_comm t] using χ_orth t

@[simp] theorem card_word (p : ℕ) : Fintype.card (Word p) = 2^p := ZMod.card _

end LinearQFT
