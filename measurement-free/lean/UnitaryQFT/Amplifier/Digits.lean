import UnitaryQFT.Amplifier.Borrow

/-! Comparing the low k bits suffices to compute the carry into position k. An initial one includes equality, so threshold zero also tests an empty register. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

def initial (inclusive : Bool) (x t : ℕ) :=
  if inclusive then decide (x ≤ t) else decide (x < t)

def test (inclusive : Bool) (x t k : ℕ) :=
  initial inclusive (x % 2^k) (t % 2^k)

theorem lowBit (x i : ℕ) :
    x % 2^(i+1) = x % 2^i + (if x.testBit i then 2^i else 0) := by
  have h := Nat.mod_add_div (x % (2^i*2)) (2^i)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at h
  rw [pow_succ,←h,Nat.testBit_eq_decide_div_mod_eq]
  have hc : x / 2^i % 2 = 0 ∨ x / 2^i % 2 = 1 := by omega
  rcases hc with h0|h1 <;> simp [*]

theorem testStep (b : Bool) (x t k : ℕ) :
    test b x t (k+1) = borrow (t.testBit k) (x.testBit k) (test b x t k) := by
  have hx := Nat.mod_lt x (show 0 < 2^k by positivity)
  have ht := Nat.mod_lt t (show 0 < 2^k by positivity)
  unfold test initial borrow
  rw [lowBit,lowBit t]
  cases b <;> cases t.testBit k <;> cases x.testBit k <;> simp <;> omega

@[simp] theorem testZero (b : Bool) (x t : ℕ) : test b x t 0 = b := by
  cases b <;> simp [test,initial] <;> omega

theorem testLast {m : ℕ} (b : Bool) (x : Word m) {t : ℕ} (ht : t < 2^m) :
    test b x.val t m = initial b x.val t := by
  rw [test,Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt ht]

end UnitaryQFT.Preprocessing.Amplifier
