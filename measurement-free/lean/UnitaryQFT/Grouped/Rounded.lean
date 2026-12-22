import UnitaryQFT.Grouped.Cut

/-! Replace pi over four and the reciprocal factorials only after the degree cut. The absolute weight estimate sums the entrywise rounding error without counting all possible multiplicity vectors. -/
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


open Select

def scale (p : ℕ) : ℂ := ↑(Circle.value (p+5))
def coefficient (x : ListOf g p) :=
  scale p ^ degree x * Quotients.numerator (correct (slots p) x)
def rounded (z : Fin g → ℂ) (x : ListOf g p) :=
  if eligible (slots p) x then weight z x * coefficient x else 0
def approximate (p : ℕ) (z : Fin g → ℂ) := 1 + ∑ x : ListOf g p, rounded z x

theorem scale_le (p : ℕ) : ‖scale p‖ ≤ 1 := by
  obtain ⟨hl,hu,_⟩ := Circle.error (p+5)
  rw [scale,Complex.norm_real,Real.norm_of_nonneg hl]
  linarith [Real.pi_lt_four]

theorem scale_err (p : ℕ) : ‖scale p-angle‖ ≤ 2/(2:ℝ)^Quotients.limit p := by
  obtain ⟨_,hu,he⟩ := Circle.error (p+5)
  rw [norm_sub_rev,scale,angle,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  exact he

theorem inverse_le (x : ListOf g p) : ‖inverses x‖ ≤ 1 := by
  rw [inverses,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_div,norm_one,Complex.norm_natCast,div_le_one (by positivity)]
  exact Nat.one_le_cast.mpr (Nat.factorial_pos _)

theorem coefficient_error (hp : 2 ≤ p) (hg : g < 2^p)
    {x : ListOf g p} (hx : degree x ≤ slots p) :
    ‖coefficient x - angle^degree x * inverses x‖ ≤
      (2^p:ℝ)*(3/2^Quotients.limit p) := by
  have ht := Quotients.power_gap (scale_le p) angle_le (scale_err p) (degree x)
  refine (Inner.close_prod (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (scale_le _))
    (inverse_le x) ht (Quotients.factorial_error hp hg hx)).trans ?_
  have hd : (degree x:ℝ) ≤ 2^p := by exact_mod_cast hx.trans (Sampling.budget hp).limit
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (3:ℝ)/2^Quotients.limit p))
  exact le_of_eq (by ring)

theorem round_error (hp : 2 ≤ p) (hg : g < 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ‖approximate p z - (1+∑ x : ListOf g p, selected z x)‖ ≤
      2*((2^p:ℝ)*(3/2^Quotients.limit p)) := by
  rw [approximate,add_sub_add_left_eq_sub,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (total hp hg.le h) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [rounded,selected,term]
  split
  · next hx =>
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (coefficient_error hp hg (of_decide_eq_true hx).2)
      (norm_nonneg _)
  · rw [sub_self,norm_zero];positivity

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
