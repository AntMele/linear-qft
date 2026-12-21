import UnitaryQFT.Product.RemainderLabels

/-! Regroup the weighted bit products by chunk pair. The final,
possibly shorter chunks use zero padding on the high bits. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT

variable {s p q : ℕ}

def paircoef (s p a l : ℕ) : ℝ := (sign s p a l:ℝ) / 2^shift s p a l

def truncated (s p a x y : ℕ) : ℝ :=
  (∑ l : Fin (steps s p + 1), paircoef s p a l.val) * x * y

theorem bit_sum (x : Word s) (a q : ℕ) :
    ∑ i : Fin q, (2:ℝ)^i.val * (if bit x (i.val+q*a) then 1 else 0) =
      ((part q x.val a).val : ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (binary_word (part q x.val a))
  push_cast at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i _ => ?_
  rw [digit_if, bit, part_val, wordDigit, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [i.isLt]

theorem coeff_eq (hp : 2*q ≤ p) (i : Label s p q) :
    coeff i = paircoef s p (offset i) i.2.1.val *
      (2:ℝ)^i.2.2.1.val * 2^i.2.2.2.val := by
  by_cases h : sign s p (offset i) i.2.1.val = 0
  · simp [coeff, paircoef, h]
  have hmin := shift_min h
  have he : (2:ℝ)^shift s p (offset i) i.2.1.val =
      2^exponent i * (2^i.2.2.1.val * 2^i.2.2.2.val) := by
    rw [←pow_add, ←pow_add, exponent, Nat.sub_add_cancel (by omega)]
  rw [coeff, paircoef, he]
  field_simp

theorem expand (hp : 2*q ≤ p) (w : Shift s) :
    approx p q w =
      ∑ z : Fin (blocks s q) × Fin (blocks s q),
        truncated s p (q*z.1.val + q*z.2.val)
          (part q w.1.val z.1.val).val (part q w.2.val z.2.val).val := by
  rw [approx, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [truncated, sum_mul, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [←bit_sum w.1, mul_sum, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [←bit_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_eq hp]
  simp only [offset, readX, readY]
  ring

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
