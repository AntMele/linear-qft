import UnitaryQFT.Product.DigitCharge

/-! The denominator of a live Taylor term also covers both arrays
of digit addresses. Hence natural subtraction in the comparison never
truncates the exponent of an accepted term. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset
open scoped Real Classical

variable {s p q : ℕ}

theorem excess_charge (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) (h : ∀ i, coeff (j.2 i) ≠ 0) :
    2*j.1.val*(logSize s+6) ≤ excess j := by
  rcases Nat.eq_zero_or_pos j.1.val with hk|hk
  · rw [hk]
    simp
  have h₀ : 0 < q := by rw [hq,paperWidth]; positivity
  have hb : (logSize s)^2 ≤ q :=
    (Nat.pow_le_pow_right (by omega : 0 < logSize s) (by decide : 2 ≤ 4)).trans
      ((paper_width_bounds (by omega : 1 ≤ s)).2.2.1.trans_eq hq.symm)
  have he (i : Fin j.1.val) : 15+8*logSize s ≤ exponent (j.2 i) := by
    have := exponent_floor hp _ (h i)
    nlinarith
  unfold excess
  refine Nat.le_sub_of_add_le ?_
  calc
    _ ≤ j.1.val*(15+8*logSize s) := by nlinarith [Nat.le_mul_of_pos_left (logSize s) hk]
    _ = ∑ _ : Fin j.1.val, (15+8*logSize s) := by simp
    _ ≤ _ := sum_le_sum fun i _ => he i

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
