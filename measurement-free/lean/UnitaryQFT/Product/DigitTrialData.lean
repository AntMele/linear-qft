import UnitaryQFT.Product.DigitCoin
import UnitaryQFT.Product.DigitWeight

/-! To sample a term of degree k we select k pairs of binary digits.
The powers of two in the selected digits and in the coefficients
pay for the random addresses. One final draw accounts for the rest. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Encoding
open scoped Real Classical
variable {s p q : ℕ}

abbrev Coins (s q : ℕ) := Digits s (degree s q) × Word (32*s)

def trialPower (j : Terms s p q) (z : Digits s (degree s q)) :=
  excess j + digitPower j.1.val z - 2*j.1.val*(logSize s+6)

def trial (j : Terms s p q) (z : Coins s q) : Prop :=
  (∀ i, coeff (j.2 i) ≠ 0) ∧ digitPass j.1.val z.1 ∧ lowDraw (trialPower j z.1) z.2

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
