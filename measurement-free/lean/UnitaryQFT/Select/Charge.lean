import UnitaryQFT.Select.Shape

/-! The first sort is affordable because only the short keys move. In the second sort each row is long, but there are sufficiently few rows to absorb both logarithms. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


namespace Fits

theorem limit (h : Fits c m p d q v) : q+2 ≤ 2^d :=
  (show q+2 ≤ (p+2)^3 by
    have := h.split
    exact (show q+2 ≤ p+2 by omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans h.lower_width

theorem volume (h : Fits c m p d q v) : 2^q * 2^d = 2^p := by rw [←pow_add,h.split]

theorem mark (h : Fits c m p d q v) : markCost (q+1) q ≤ 8800000 * 2^p := by
  have hq : q ≤ p := by have := h.split;omega
  unfold markCost
  rw [pow_succ 2 q]
  calc
    _ ≤ 2^q*2*(p+2)^2*(2200000*(2*(p+2))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.mul_le_mul_left _ (by omega))
    _ = 8800000*(2^q*(p+2)^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ h.lower_width).trans_eq h.volume)

theorem dataSort (h : Fits c m p d q v) : Order.cost v q (2^d) ≤ 6300000*2^p := by
  have hs : v ≤ q := h.small
  have hq := h.split
  have hd := h.limit
  calc
    _ ≤ 2^q*(2100000*(3*2^d)) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show v+1 ≤ p+2 by omega) 2)).trans h.few)
        (Nat.mul_le_mul_left _ (show q+2^d+v+1 ≤ 3*2^d by omega))
    _ = 6300000*(2^q*2^d) := by ring
    _ = _ := by rw [h.volume]

theorem movement (h : Fits c m p d q v) :
    c.bill (2^q) m (q+2^d) ≤ 6*c.constant*2^p := by
  have hs : 2^q+m ≤ 2^(q+1) := by rw [add_comm];exact h.wide
  have hd := h.limit
  calc
    _ ≤ _ := c.bound (q+2^d) (by positivity) hs
    _ ≤ c.constant*(2^q*2)*(3*2^d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [← pow_succ];exact hs)) (by omega)
    _ = 6*c.constant*(2^q*2^d) := by ring
    _ = _ := by rw [h.volume]

theorem forwardSize (h : Fits c m p d q v) :
    secondCost c m q (2^d) (q+1) v ≤ (16000000+6*c.constant)*2^p := by
  have ht := h.rows_le
  have hd := h.limit
  have ht₁ : c.size m*(q+(1+2^d))+m*q ≤ 2*2^p := by
    calc
      _ ≤ (c.size m+m)*(2*2^d) := by
        rw [add_mul];exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 2^q*(2*2^d) := Nat.mul_le_mul_right _ ht
      _ = _ := by rw [mul_left_comm,h.volume]
  have ht₂ : 400*(2^q+c.size m+m)*(q+2^d+1) ≤ 1600*2^p := by
    calc
      _ ≤ 400*(2*2^q)*(2*2^d) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 1600*(2^q*2^d) := by ring
      _ = _ := by rw [h.volume]
  have h₁ := h.mark
  have h₂ := h.dataSort
  have h₃ := h.movement
  unfold secondCost gatherCost
  rw [add_mul 16000000]
  omega

end Fits

end Select

end UnitaryQFT.Preprocessing.Wired
