import UnitaryQFT.Payloads.Load

/-! The index is expanded once. All subsequent operations cost a constant number of gates per bit, in addition to the sampler and the row circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

set_option maxHeartbeats 1000000 in
theorem write_le {a j o h s b d w : ℕ} (hw : 1 ≤ w) (ha : a ≤ w)
    (hj : j ≤ w) (ho : o ≤ 3*w) (hh : h ≤ w) (hd : d ≤ w) :
    budget a j o h s b d ≤ 3000000*w*(s+1)+b := by
  have h₁ := Nat.mul_le_mul_right s ha
  have h₂ := Nat.mul_le_mul_right s hj
  have h₃ := Nat.mul_le_mul_right s hh
  have h₄ := Nat.le_mul_of_pos_left s hw
  unfold budget signBudget changeCost fieldsBudget extraBudget
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

theorem load_le {a n k m j o h s b d l w : ℕ} (hw : 1 ≤ w) (ha : a ≤ w)
    (hj : j ≤ w) (ho : o ≤ 3*w) (hh : h ≤ w) (hd : d ≤ w)
    (hs : 2+(a+n*k) ≤ initialWidth a n k m) (hr : initialWidth a n k m ≤ 15*w) :
    loadBudget a n k m j o h s b d l ≤ 3100000*w*(s+1)+b+l := by
  have hw' := write_le (b:=b) (s:=s) hw ha hj ho hh hd
  have h₁ := Nat.mul_le_mul_right s hj
  have h₂ := Nat.mul_le_mul_right s hh
  rw [loadBudget]
  rw [Nat.mul_assoc 3100000]
  rw [Nat.mul_assoc 3000000] at hw'
  rw [Nat.mul_add w, Nat.mul_one] at hw' ⊢
  omega

end Payloads

end UnitaryQFT.Preprocessing.Wired
