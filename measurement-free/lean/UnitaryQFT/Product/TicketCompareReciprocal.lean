import Mathlib.Data.Nat.Basic

/-! Zero-based fractional digits. The reciprocal of 1 uses the
nonterminating expansion 0.111…, so all factors have the same form. -/
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny

def reciprocalBit (j h : ℕ) : Bool :=
  if j = 1 then true else decide (j ≤ 2 * (2^h % j))

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
