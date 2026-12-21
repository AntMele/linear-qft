import UnitaryQFT.Product.PaperSizes
import UnitaryQFT.Product.Remainder

/-! Pad each of the five fields to the bit length from Appendix G.
The resulting power of two is polynomial in the input width. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT

variable {s : ℕ}

abbrev Padded (s : ℕ) :=
  (Word (logSize s) × Word (logSize s)) × Word (logSize s) × Word (logSize s) × Word (logSize s)

theorem padded_card (s : ℕ) : Fintype.card (Padded s) = 2^(5*logSize s) := by
  simp only [Padded, Fintype.card_prod, LinearQFT.Word, ZMod.card]
  rw [mul_comm 5, pow_mul]
  ring

theorem padded_size (hs : 1 ≤ s) : Fintype.card (Padded s) ≤ (4*s)^5 := by
  rw [padded_card,mul_comm 5,pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 2^(Nat.log 2 s+2) := Nat.pow_le_pow_right (by decide) (paper_width_bounds hs).2.1
    _ ≤ _ := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
