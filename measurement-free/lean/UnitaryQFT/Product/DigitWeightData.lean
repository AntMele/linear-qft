import UnitaryQFT.Product.TicketCompareReciprocal
import UnitaryQFT.Product.PaperSizes
import UnitaryQFT.Fourier.Kernel

/-! Digit positions start at zero. We use 0.111… for one and the
terminating expansion for the other dyadic numbers in the unit interval. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset
open scoped Real Classical

variable {s k K : ℕ}

def digitBit (x : ℝ) (i : ℕ) : Bool :=
  if x = 1 then true else decide (2*⌊2^i*x⌋₊ < ⌊2^(i+1)*x⌋₊)

def digitMass (x : ℝ) (i : ℕ) : ℝ :=
  if digitBit x i then 1/2^(i+1) else 0

abbrev Digits (s K : ℕ) :=
  (Fin K → Word (logSize s+6)) × (Fin K → Word (logSize s+6))

def digitPass (k : ℕ) (z : Digits s K) : Prop :=
  ∀ i : Fin K, i.val < k →
    digitBit (π/4) (z.1 i).val = true ∧ reciprocalBit (i.val+1) (z.2 i).val = true

def digitPower (k : ℕ) (z : Digits s K) :=
  ∑ i : Fin K, if i.val < k then (z.1 i).val + (z.2 i).val + 2 else 0

def digitWeight (k : ℕ) (z : Digits s K) : ℝ :=
  if digitPass k z then 1/2^digitPower k z else 0

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
