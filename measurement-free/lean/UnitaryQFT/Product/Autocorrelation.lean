import UnitaryQFT.Product.Spectrum
import UnitaryQFT.Product.AxisTransform

/-! The shared transcript in Appendix G. Averaging over the shift
squares the Fourier amplitudes separately for each transcript. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open Finset
open scoped ComplexConjugate
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {J : Type} [Fintype J]

local notation "G" => Grid M I

omit [DecidableEq I] in
theorem conjugate (u x : G) : conj (wave u x) = wave u (-x) := by
  rw [wave,wave,dotProduct_neg,Cyclic.Sample.conj_char]

theorem coeff_sum (f : J → G → ℂ) (u : G) :
    coeff (fun x => ∑ j, f j x) u = ∑ j, coeff (f j) u := by
  simp only [coeff,sum_mul]
  rw [sum_comm,sum_div]

theorem coeff_avg (f : J → G → ℂ) (u : G) :
    coeff (fun x => (∑ j, f j x) / Fintype.card J) u =
      (∑ j, coeff (f j) u) / Fintype.card J := by
  rw [← coeff_sum]
  simp only [coeff,div_mul_eq_mul_div,← sum_div]
  rw [div_right_comm]

theorem translate (f : G → ℂ) (u t : G) :
    coeff (fun x => f (t+x) * conj (f t)) u =
      coeff f u * conj (f t * wave u (-t)) := by
  unfold coeff
  rw [div_mul_eq_mul_div,sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
  intro x
  simp only [show Equiv.addLeft t x = t+x from rfl,map_mul,conjugate,neg_neg,neg_add,wave_add]
  have hw : wave u (-t) * wave u t = 1 := by
    rw [← wave_add,neg_add_cancel]
    simp [wave]
  linear_combination - f (t+x) * conj (f t) * wave u (-x) * hw

def ac (f : G → ℂ) (x : G) :=
  (∑ t, f (t+x) * conj (f t)) / Fintype.card G

theorem coeff_ac (f : G → ℂ) (u : G) :
    coeff (ac f) u = (↑(‖coeff f u‖^2) : ℂ) := by
  unfold ac
  rw [coeff_avg (fun t x => f (t+x) * conj (f t))]
  simp_rw [translate,← mul_sum,← map_sum,mul_div_assoc,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp only [coeff,map_div₀,map_natCast]

def shared (f : J → G → ℂ) (x : G) := ∑ j, ac (f j) x

theorem coeff_shared (f : J → G → ℂ) (u : G) :
    coeff (shared f) u = (↑(∑ j, ‖coeff (f j) u‖^2) : ℂ) := by
  unfold shared
  rw [coeff_sum (fun j => ac (f j))]
  simp [coeff_ac]

theorem tail_shared (S : Finset G) (f : J → G → ℂ) :
    tail S (shared f) = ∑ j, ∑ u ∈ univ \ S, ‖coeff (f j) u‖^2 := by
  unfold tail
  rw [sum_comm (s:=univ) (t:=univ \ S)]
  refine sum_congr rfl fun u _ => ?_
  rw [coeff_shared,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem mass_shared (f : J → G → ℂ) (hf : ∀ t, ∑ j, ‖f j t‖^2 ≤ 1) :
    ∑ u, ‖coeff (shared f) u‖ ≤ 1 := by
  have ha : (↑(∑ u, ‖coeff (shared f) u‖) : ℂ) = shared f 0 := by
    conv => rhs; rw [← inversion (shared f) 0]
    simp only [cut,Complex.ofReal_sum]
    refine sum_congr rfl fun u _ => ?_
    have hw : wave u 0 = 1 := by simp [wave]
    rw [hw,mul_one,coeff_shared,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  have hb : shared f 0 = (↑((∑ t, ∑ j, ‖f j t‖^2) / (Fintype.card G:ℝ)) : ℂ) := by
    simp only [shared,ac,add_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,← sum_div,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [sum_comm]
  rw [Complex.ofReal_injective (ha.trans hb)]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := G))).mpr
  simpa using sum_le_sum (s:=univ) (fun t _ => hf t)

end UnitaryQFT.Product.Residual
