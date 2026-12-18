import LinearQFT.Fourier.Digits

/-!
Digit-by-digit subtraction modulo 2^p. The borrow is defined here from the
true difference for the proof. Only the two input bits and the previous
borrow appear on the left of the two update equations.
-/

namespace LinearQFT.DecodeRAM

variable {p k : ℕ}

def loan (x y : Word p) (k : ℕ) :=
  ((x-y).val % 2^k + y.val % 2^k) / 2^k

theorem loan_zero (x y : Word p) : loan x y 0 = 0 := by simp [loan,Nat.mod_one]

theorem loan_lt (x y : Word p) (k : ℕ) : loan x y k < 2 := by
  have hp := pow_pos (by decide : 0 < (2:ℕ)) k
  rw [loan, Nat.div_lt_iff_lt_mul hp]
  have hx := Nat.mod_lt (x-y).val hp
  have hy := Nat.mod_lt y.val hp
  omega

theorem loan_invariant (x y : Word p) (hk : k ≤ p) :
    x.val % 2^k + 2^k * loan x y k = (x-y).val % 2^k + y.val % 2^k := by
  have hh : ((x-y).val % 2^k + y.val % 2^k) % 2^k = x.val % 2^k := by
    rw [← Nat.add_mod, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk), ← ZMod.val_add, sub_add_cancel]
  rw [loan, ← hh, Nat.mod_add_div]

theorem loan_step (x y : Word p) (hk : k < p) :
    digit x.val k + 2 * loan x y (k+1) =
      digit (x-y).val k + digit y.val k + loan x y k := by
  have ht := loan_invariant x y hk
  rw [mod_digit, mod_digit (x-y).val, mod_digit y.val, pow_succ] at ht
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^k by positivity)
  nlinarith only [ht,loan_invariant x y hk.le]

theorem diff_digit (x y : Word p) (hk : k < p) :
    (digit x.val k + 2 - (digit y.val k + loan x y k)) % 2 = digit (x-y).val k := by
  have := loan_step x y hk
  have := loan_lt x y k
  have := digit_lt y.val k
  have := digit_lt (x-y).val k
  omega

theorem borrow_digit (x y : Word p) (hk : k < p) :
    (if digit y.val k + loan x y k - digit x.val k = 0 then 0 else 1) = loan x y (k+1) := by
  have := loan_step x y hk
  have := loan_lt x y (k+1)
  have := digit_lt x.val k
  have := digit_lt (x-y).val k
  split <;> omega

end LinearQFT.DecodeRAM
