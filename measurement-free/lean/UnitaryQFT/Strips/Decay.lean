import UnitaryQFT.Strips.Remainder

/-! In the weighted sum a residual costs at most P⁻²⁸, including all possible degrees and all requested digits. -/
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

open Digits
noncomputable section

open scoped Classical

variable (q : Ready p k h b d)
include q

theorem charged {u : Entry p k} (h₀ : effect h b d n u ≠ 0) :
    95*p ≤ amount b u := by
  by_cases hv : exceptional d u.2
  · exact expensive q hv
  · simp [effect,hv] at h₀

theorem entry_norm (hn : n ≤ 2^k) (u : Entry p k) :
    ‖effect h b d n u‖*rate^amount b u * (2:ℝ)^(30*p) ≤
      ‖weight k h b u.2‖*rate^(2*debit k b u.2) := by
  have hr := rate_ge
  by_cases hv : effect h b d n u = 0
  · rw [hv,norm_zero,zero_mul,zero_mul]; positivity
  have hv' : (2:ℝ)^(30*p) ≤ rate^amount b u := by
    have := charged q hv
    exact (rate_bound _).trans (pow_le_pow_right₀ rate_ge (by omega))
  have hs : ‖effect h b d n u‖ ≤ ‖weight k h b u.2‖ := by
    unfold effect
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mass_bound hn _)
    · simp
  rw [mul_assoc,two_mul,pow_add rate]
  exact mul_le_mul hs (mul_le_mul_of_nonneg_left hv' (by positivity)) (by positivity) (norm_nonneg _)

theorem weighted (hn : n ≤ 2^k) :
    ∑ u : Entry p k, ‖effect h b d n u‖*rate^amount b u ≤ 1/(2:ℝ)^(28*p) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(30*p))
  rw [sum_mul]
  refine (sum_le_sum (fun u _ => entry_norm q hn u)).trans ?_
  rw [Fintype.sum_sigma]
  refine (sum_le_sum (fun j _ => words_bound q j.val)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,card_word,Nat.cast_pow,Nat.cast_ofNat,
    div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := q.grid;have := q.large;omega)

end

end Strips

end UnitaryQFT.Preprocessing.Wired
