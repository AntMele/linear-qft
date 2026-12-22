import UnitaryQFT.Crossing.Power

/-! We first bound the discarded degrees of the inverse series and then the error of the sampled terms. Both errors decrease exponentially in the transform width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}

noncomputable section
variable (h : Ready p q)
include h

def sumTerms (p q m K : ℕ) := 1 + ∑ j ∈ range K, orderTerm p q m K (j+1)

theorem loss_budget (hm : m ≤ 2^p) :
    (m:ℝ)*‖(loss q:ℂ)‖ ≤ 1 / 2^p := by
  have hh : (m:ℝ) ≤ 2^p := by exact_mod_cast hm
  refine (mul_le_mul hh (loss_tiny h) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [two_mul,pow_add]
  field_simp

theorem tiny : ‖(loss q:ℂ)‖ < 1 := by
  refine (loss_tiny h).trans_lt ((div_lt_one (by positivity)).mpr ?_)
  exact one_lt_pow₀ (by norm_num) (by have := h.pos;omega)

theorem sum_error (ht : Budget p K) (hm : m ≤ 2^p) :
    ‖1 / (1 - (loss q:ℂ))^m - sumTerms p q m K‖ ≤ (2:ℝ)^2*(2^p)^2 * Correction.tol 1 p := by
  let v := fun k => Inverse.term m (loss q) k
  have he := inverse_tail_dyadic (tiny h) ht.positive ht.lower (loss_budget h hm)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ range (K+1), v k) _).trans
    ((add_le_add he (show _ ≤ ∑ _j ∈ range K, ((K:ℝ)+1)/2^(2^p) from ?_)).trans ?_)
  · change ‖(∑ k ∈ range (K+1), v k) - sumTerms p q m K‖ ≤
      ∑ _j ∈ range K, ((K:ℝ)+1)/2^(2^p)
    have hz : v 0 = 1 := by simp [v,Inverse.term_eq]
    rw [sum_range_succ',hz,sumTerms,add_comm _ (1:ℂ),add_sub_add_left_eq_sub,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_sub_rev]
    exact (order_error h ht.lower hm _).trans
      (div_le_div_of_nonneg_right (by gcongr;exact mem_range.mp hi) (by positivity))
  · have hm' : (K:ℝ) ≤ 2^p := by exact_mod_cast ht.limit
    have hp : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    rw [sum_const,card_range,nsmul_eq_mul,Correction.tol,Nat.div_one]
    field_simp
    nlinarith [sq_nonneg ((2:ℝ)^p-1)]

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
