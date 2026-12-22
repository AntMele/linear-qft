import UnitaryQFT.Strips.Coefficients

/-! The same integer square roots suffice up to the largest exponent of a word product. Only one precision table is prepared per strip. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Exact.Run Calibration.Recenter Fast
variable {u : Gaussian}

theorem allocate (hs : s ≤ 2049*p) (hr : r ≤ prec p) : allocation s r ≤ p+14 := by
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (by positivity)).mpr
  rw [pow_add]
  have hp := Nat.lt_two_pow_self (n:=p)
  unfold Root.bits
  unfold prec at hr
  omega

set_option maxHeartbeats 900000 in
theorem prepare_cost :
    ∃ B : ℕ, ∀ {s p : ℕ}, s ≤ 2049*p → (prepare s p).cost ≤ B*time p 18 := by
  obtain ⟨A,hA⟩ := compute_budget
  obtain ⟨C,hC⟩ := scan_bound
  refine ⟨(3*(2049*A)+16*C)*Fast.factor 14 17,fun {s p} hs => ?_⟩
  have ht (r : ℕ) (hr : r ≤ prec p) :
      (compute (allocation s r) s r).cost ≤ (p+1)*(2049*A)*(Fast.factor 14 17*time p 17) :=
    (hA ..).trans (Nat.mul_le_mul (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
      ((grow (allocate hs hr)).trans (Fast.shift ..)))
  have hh : 128*p ≤ prec p := by have := Nat.lt_two_pow_self (n:=p); unfold prec; omega
  have hw (r : ℕ) (hr : r ≤ prec p) :
      Fast.scan (2^allocation s r) ≤ 2*C*(Fast.factor 14 17*time p 17) := by
    refine (hC _).trans ?_
    have he := (grow (d:=0) (allocate hs hr)).trans
      ((raise _ (by decide : 0 ≤ 17)).trans (Fast.shift p 14 17))
    simp only [time,pow_zero,mul_one] at he
    have hx : 1 ≤ 2^allocation s r := Nat.one_le_pow _ _ (by decide)
    unfold time
    nlinarith
  simp only [prepare,long]
  refine (Nat.add_le_add (Nat.add_le_add (ht _ hh)
    (Nat.add_le_add (Nat.add_le_add (ht _ le_rfl) (ht _ hh)) (Nat.mul_le_mul_left _ (hw _ le_rfl))))
      (Nat.mul_le_mul_left _ (hw _ hh))).trans ?_
  rw [show time p 18 = time p 17*(p+1) by unfold time; ring]
  linarith [Nat.zero_le (C*Fast.factor 14 17*time p 17*p)]

theorem charge :
    ∃ B : ℕ, ∀ {p k h b d : ℕ}, Ready p k h b d →
      (prepare (k+h) p).cost ≤ B*quasi 18 (2^p) := by
  obtain ⟨B,hB⟩ := prepare_cost
  refine ⟨B,fun {_ _ _ _ _} q => ?_⟩
  exact (hB (by have := q.grid;have := q.span;omega)).trans
    (Nat.mul_le_mul_left _ (quasi_at ..))

end Strips

end UnitaryQFT.Preprocessing.Wired
