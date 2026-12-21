import UnitaryQFT.Product.RemainderTail
import UnitaryQFT.Product.RemainderBudget

/-! Appendix G.6. A uniform error bound for the sparse dyadic
description of the correction, with two s bits of series precision.
The label count and coefficient budget are in RemainderBudget. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT

variable {s p q M : ℕ} [NeZero M]

theorem angle_error (hM : M+1 = 2^p) (hp : 2*q ≤ p) (hq : 0 < q) (w : Shift s) :
    |approx p q w - correction s p M q w| ≤
      (s:ℝ)^2 * ((2:ℝ)^(2*q) / (2:ℝ)^(p * steps s p)) := by
  let Z := Fin (blocks s q) × Fin (blocks s q)
  have hc : (Fintype.card Z : ℝ) ≤ (s:ℝ)^2 := by
    simp only [Z, Fintype.card_prod, Fintype.card_fin, sq]
    exact_mod_cast Nat.mul_le_mul (blocks_le s hq) (blocks_le s hq)
  rw [expand hp, correction]
  change |(∑ z : Z, _) - (∑ z : Z, _)| ≤ _
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (2:ℝ)^(2*q) / (2:ℝ)^(p * steps s p)) ?_).trans ?_
  · intro z _
    exact pair_error hM s _ (part q w.1.val z.1.val) (part q w.2.val z.2.val)
  · rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem accurate (hM : M+1 = 2^p) (hp : p = 8*q) (hq : 0 < q) (hl : s ≤ 2^q)
    (hs : p ≤ s) (w : Shift s) :
    ‖turn (approx p q w) - turn (correction s p M q w)‖ ≤ 1/(2:ℝ)^s := by
  have hpp : 0 < p := by omega
  have ht := (steps_bound s hpp).1
  have hs' : (s:ℝ) ≤ 2^q := by exact_mod_cast hl
  rw [turn, turn]
  refine (phase_lipschitz _ _).trans ?_
  rw [←mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  calc
    _ ≤ 8 * ((2^q:ℝ)^2 * (2^(2*q) / 2^(p * steps s p))) := by
      exact mul_le_mul (by linarith [Real.pi_lt_four])
        ((angle_error hM (by omega) hq w).trans (by gcongr))
        (abs_nonneg _) (by norm_num)
    _ = (2:ℝ)^(3+q*2+2*q) / 2^(p * steps s p) := by
      rw [pow_add, pow_add, pow_mul]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
