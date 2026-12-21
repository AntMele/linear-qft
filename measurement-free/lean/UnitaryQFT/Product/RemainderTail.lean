import UnitaryQFT.Product.RemainderExpand

/-! The truncated series overestimates the true correction by exactly
the tail of a geometric series on the pairs retained in the cyclic layer.
The omitted pairs are represented exactly. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT

variable {s p a M q : ℕ}

theorem truncated_inside (ha : a < s) (hb : s ≤ p+a) (x y : ℕ) :
    truncated s p a x y = -((2:ℝ)^a * x * y / 2^s) *
      (∑ i ∈ range (steps s p), 1 / (2:ℝ)^(p*(i+1))) := by
  rw [truncated, Fin.sum_univ_succ]
  have h0 : paircoef s p a 0 = 0 := by
    simp [paircoef, sign, not_le.mpr ha, hb]
  rw [Fin.val_zero, h0, zero_add, sum_mul, sum_mul,
    ←Fin.sum_univ_eq_sum_range (fun i => 1 / (2:ℝ)^(p*(i+1))), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : (2:ℝ)^s = 2^a * 2^(s-a) := by rw [←pow_add, Nat.add_sub_of_le ha.le]
  simp only [paircoef, sign, not_le.mpr ha, hb, shift, Fin.val_succ, Nat.succ_ne_zero,
    if_true, if_false, Int.cast_neg, Int.cast_one, pow_add]
  rw [he]
  field_simp

theorem truncated_outside (hb : p+a < s) (x y : ℕ) :
    truncated s p a x y = (2:ℝ)^a * x * y / 2^s := by
  have ha : a < s := by omega
  have he : (2:ℝ)^s = 2^a * 2^(s-a) := by rw [←pow_add, Nat.add_sub_of_le ha.le]
  rw [truncated, Fin.sum_univ_succ]
  simp [paircoef, sign, not_le.mpr ha, not_le.mpr hb, shift, he]
  field_simp

theorem truncated_tail [NeZero M] (hM : M+1 = 2^p) (s a x y : ℕ) :
    truncated s p a x y - Product.remainder s p M a x y =
      if a < s ∧ s ≤ p+a then
        ((2:ℝ)^a*x*y/2^s) * (1 / (M * (2:ℝ)^(p * steps s p)))
      else 0 := by
  by_cases ha : a < s
  · by_cases hb : s ≤ p+a
    · rw [truncated_inside ha hb, Product.remainder, if_neg (not_le.mpr ha), if_pos hb,
        if_pos ⟨ha,hb⟩]
      have h := Product.geometric hM (steps s p)
      rw [neg_div, div_eq_mul_one_div ((2:ℝ)^a*x*y/2^s), h]
      ring
    · rw [truncated_outside (lt_of_not_ge hb)]
      simp [Product.remainder, not_le.mpr ha, hb]
  · simp [truncated, paircoef, sign, Product.remainder, ha, le_of_not_gt ha]

theorem pair_error [NeZero M] (hM : M+1 = 2^p) (s a : ℕ) (x y : Word q) :
    |truncated s p a x.val y.val - Product.remainder s p M a x.val y.val| ≤
      (2:ℝ)^(2*q) / (2:ℝ)^(p * steps s p) := by
  rw [truncated_tail hM]
  split
  next h =>
    have hm : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have hx : (x.val:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast (ZMod.val_lt x).le
    have hy : (y.val:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast (ZMod.val_lt y).le
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((2:ℝ)^s * 2^q * 2^q / 2^s) * (1 / (1 * 2^(p * steps s p))) := by
        gcongr <;> first | exact h.1.le | norm_num
      _ = _ := by rw [two_mul, pow_add]; field_simp
  next => rw [abs_zero]; positivity

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
