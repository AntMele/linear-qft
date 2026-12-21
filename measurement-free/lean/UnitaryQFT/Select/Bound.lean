import UnitaryQFT.Select.Hybrid

/-! The bound charges the first sort, the long table, both directions of address routing and every use of the short table. The conditions concern fixed input dimensions, independently of the data. -/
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


structure Ready (c : Machine) (m p d k : ℕ) : Prop where
  positive : 0 < m+k
  size : (m+k)*(p+2) ≤ 2^p
  limit : allowance c*(c.size k+1)*(p+2)^5 ≤ 2^p
  short : (d+2)^3 ≤ p+2
  pad : 2^d*(d+2)^3 ≤ 2^p

def hybridFactor (c : Machine) := 165000000 + 4*c.constant + factor c

namespace Ready

theorem packed (h : Ready c m p d k) : (c.size k+1)*(p+2) ≤ 2^p := by
  refine le_trans ?_ h.limit
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by unfold allowance;positivity))
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)

theorem bills (h : Ready c m p d k) :
    c.bill m k p + c.bill m k 1 ≤ 4*c.constant * 2^p := by
  have hk := h.positive
  have ht := h.size
  have hy : m+k ≤ 2^p := (Nat.le_mul_of_pos_right _ (by omega : 0 < p+2)).trans ht
  apply (Nat.add_le_add (c.bound p (by omega) hy) (c.bound 1 (by omega) hy)).trans
  calc
    _ ≤ c.constant*(m+k)*(4*(p+2)) := by
      rw [←mul_add];exact Nat.mul_le_mul_left _ (by omega)
    _ = 4*c.constant*((m+k)*(p+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem charge (h : Ready c m p d k) :
    hybridCost c m p d k ≤ hybridFactor c * 2^p := by
  have hc := h.bills
  have hp := h.packed
  have hs := h.size
  have hw := (Nat.mul_le_mul_left m h.short).trans
    ((Nat.mul_le_mul_right _ (Nat.le_add_right m k)).trans hs)
  have he := h.pad
  have hl := (Nat.le_self_pow (by decide : 3 ≠ 0) (d+2)).trans h.short
  have hd : m*d ≤ 2^p :=
    (Nat.mul_le_mul (Nat.le_add_right m k) (by omega : d ≤ p+2)).trans hs
  have hr : 2^d ≤ 2^p :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (d+2)^3)).trans he
  unfold hybridCost returnCost reduceCost hybridFactor batchCost
  rw [mul_assoc 82000000,add_mul m (2^d)]
  rw [add_mul _ (factor c),add_mul 165000000]
  have hm := Nat.mul_le_mul (Nat.le_add_right m k) (Nat.le_add_right p 2)
  have := hm.trans hs
  rw [add_mul _ _ (p+2),mul_add m p 2] at hs
  rw [add_mul _ 1,one_mul,mul_add] at hp
  omega

end Ready

end Select

end UnitaryQFT.Preprocessing.Wired
