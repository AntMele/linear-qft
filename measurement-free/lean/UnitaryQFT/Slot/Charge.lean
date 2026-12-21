import UnitaryQFT.Slot.Report

/-! Counting the sample register and the reversible computation for one inverse factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

theorem draw_bound (hb : Budget p K) : drawWidth K p ≤ 160*2^p := by
  have ha := Nat.lt_two_pow_self (n:=p)
  have hc := hb.upper
  have hd := hb.limit
  simp only [drawWidth, digitWidth, coinWidth, Sampling.reserve, pow_add, Nat.mul_add]
  omega

private theorem square_le (hp : 4 ≤ p) : p^2 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2]
    nlinarith

set_option maxHeartbeats 1500000 in
theorem flag_bound (hb : Budget p K) (hp : 4 ≤ p) (h : n ≤ v*2^p) :
    flagCost K p n ≤ (v+1000000000)*2^p := by
  have ha := Nat.lt_two_pow_self (n:=p)
  have hc := hb.upper
  have hd := hb.limit
  have he := square_le hp
  simp only [flagCost, choiceCost, checkCost, sortedCost, resultCost, validCost, hitCost,
    probeCost, countCost, posCost, locCost, allCost, oneCost, askCost, halfCost, onCost,
    sourceWidth, coinWidth, queryWidth, sliceWidth, pickWidth, digitWidth, Unary.size,
    cost, price, width, Sampling.reserve, pow_add]
  ring_nf at hc h ⊢
  omega

end Slot

end UnitaryQFT.Preprocessing.Wired
