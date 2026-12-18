import LinearQFT.Control.Word

/-!
There is no unit-cost multiplication of two input-dependent words.
We use schoolbook multiplication, starting at the low bit, for the
occasional product of a block index and a block length.
-/

namespace LinearQFT.Control

def shiftAdd (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => shiftAdd x y k + if x.testBit k then y <<< k else 0

theorem shiftAdd_eq (x y k : ℕ) : shiftAdd x y k = (x % 2^k)*y := by
  induction k with
  | zero => simp [shiftAdd,Nat.mod_one]
  | succ k ih =>
    rw [shiftAdd,ih,mod_digit,add_mul,digit_if,Nat.shiftLeft_eq]
    cases x.testBit k <;> simp [mul_comm]

theorem shiftAdd_bound (x y k : ℕ) :
    bits (shiftAdd x y k) ≤ bits x + bits y := by
  rw [shiftAdd_eq]
  exact (bits_mono (Nat.mul_le_mul_right y (Nat.mod_le x _))).trans (bits_mul x y)

theorem shiftAdd_final (x y : ℕ) : shiftAdd x y (bits x) = x*y := by
  rw [shiftAdd_eq,Nat.mod_eq_of_lt (bits_fit x)]

end LinearQFT.Control
