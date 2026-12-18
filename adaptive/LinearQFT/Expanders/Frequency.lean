import LinearQFT.Fourier.QFT
import Mathlib.Data.ZMod.ValMinAbs

/-! Translations detect frequencies outside a small square around zero. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

open scoped Real ComplexConjugate

abbrev Point (p : ℕ) := Word p × Word p

variable {p : ℕ}

def tiny (x : Word p) : Prop := 16 * x.valMinAbs.natAbs < 2^p

instance (x : Word p) : Decidable (tiny x) := inferInstanceAs (Decidable (_ < (2:ℕ)^p))

theorem turn_lower (x : ℝ) (hx : |x| ≤ 1/2) :
    16 * x^2 ≤ ‖turn x - 1‖^2 := by
  have hh : |2 * π * x| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith [Real.pi_pos]
  rw [turn,phase_sub_sq]
  have he := Real.cos_le_one_sub_mul_cos_sq hh
  rw [show 2 / π^2 * (2 * π * x)^2 = 8 * x^2 by
    field_simp [Real.pi_pos.ne']; ring] at he
  linarith

theorem χ_int (a : ℤ) (p : ℕ) : χ (a : Word p) = turn ((a:ℝ)/2^p) := by
  cases a with
  | ofNat a => simpa using χ_nat p a
  | negSucc a =>
    rw [show Int.negSucc a = -((a+1 : ℕ) : ℤ) by rfl, Int.cast_neg,Int.cast_natCast,χ_neg,
      χ_nat,Int.cast_neg,Int.cast_natCast,neg_div,turn,turn,mul_neg,phase_neg]

theorem far (x : Word p) (h : ¬ tiny x) : 1/16 ≤ ‖χ x - 1‖^2 := by
  let t : ℝ := x.valMinAbs / (2:ℝ)^p
  have hb : (x.valMinAbs.natAbs:ℝ)*2 ≤ (2:ℝ)^p := by
    have hu := ZMod.natAbs_valMinAbs_le x
    exact_mod_cast (show x.valMinAbs.natAbs*2 ≤ 2^p by omega)
  have hl : (2:ℝ)^p ≤ 16*x.valMinAbs.natAbs := by
    exact_mod_cast (le_of_not_gt h : 2^p ≤ 16*x.valMinAbs.natAbs)
  have he : |t| = (x.valMinAbs.natAbs:ℝ)/(2:ℝ)^p := by
    unfold t
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
    simp
  have hu : |t| ≤ 1/2 := by rw [he,div_le_iff₀ (by positivity)]; linarith
  have hd : 1/16 ≤ |t| := by rw [he,le_div_iff₀ (by positivity)]; linarith
  have hh : χ x = turn t := by simpa [t] using χ_int x.valMinAbs p
  rw [hh]
  refine le_trans ?_ (turn_lower t hu)
  have hsq := pow_le_pow_left₀ (by norm_num) hd 2
  rw [sq_abs] at hsq
  linarith

end LinearQFT.Expanders
