import UnitaryQFT.Product.LabelFlags

/-! The sign and the factor of i determine the phase of a Taylor
monomial. Its factorial, the normalization and all the dyadic
denominators are positive, so we can drop them when computing it. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset Taylor UnitaryQFT.Correction

variable {s p q : ℕ}

def axial (v : Header s) : Flags :=
  (!v.2.1.1,v.2.1.2,true)

private theorem test_factor (i : Label s p q) :
    (tests s p q).coeff i =
      ((2*Real.pi / 2^exponent i : ℝ):ℂ) * flagValue (axial (describe i)) := by
  rcases signs s p (offset i) i.2.1.val with h|h|h <;>
    simp [tests,coeff,axial,describe,h,flagValue] <;> ring

private theorem unit_scale {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitPart ((c:ℂ)*z) = unitPart z := by
  by_cases h : z = 0
  · simp [h]
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [unitPart,if_neg (mul_ne_zero hc' h),unitPart,if_neg h,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hc.le,Complex.ofReal_mul,mul_div_mul_left _ _ hc']

theorem unit_weight (j : Terms s p q) :
    unitPart (UnitaryQFT.Correction.weight (tests s p q) (degree s q) j) =
      unitPart (∏ i, flagValue (axial (describe (j.2 i)))) := by
  let c : ℝ := (7/8:ℝ) * (↑j.1.val.factorial : ℝ)⁻¹ *
    ∏ i, (2*Real.pi / 2^exponent (j.2 i) : ℝ)
  have hc : 0 < c := by
    have := Nat.factorial_pos j.1.val
    unfold c
    positivity
  conv_rhs => rw [← unit_scale hc]
  change unitPart ((7/8:ℂ) * (↑j.1.val.factorial : ℂ)⁻¹ *
    ∏ i, (tests s p q).coeff (j.2 i)) = _
  simp only [test_factor,prod_mul_distrib,c,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_prod,mul_assoc]

def testSlot (v : Header s) (r : Bool × Bool) : Slot := (r.1 && r.2,axial v)

def termSlot (i : Label s p q) (w : Shift s) :=
  testSlot (describe i) (readX i w.1, readY i w.2)

theorem term_value (j : Terms s p q) (w : Shift s) :
    value j w =
      if decide (∀ i, (termSlot (j.2 i) w).1 = true)
      then unitPart (∏ i, flagValue (termSlot (j.2 i) w).2) else 0 := by
  rw [value,unit_weight]
  simp only [accept,tests,Taylor.passes,termSlot,testSlot,Bool.and_eq_true,decide_eq_true_eq,
    forall_and]
  split_ifs <;> simp_all

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
