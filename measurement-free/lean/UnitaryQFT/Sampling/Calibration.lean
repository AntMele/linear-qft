import UnitaryQFT.Sampling.Trial

/-! At the chosen slot count, the mean amplitude cancels the scale up to the rounding and truncation errors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

structure Budget (p K : ℕ) : Prop where
  positive : 0 < p
  lower : 2^p ≤ p*K
  upper : K*p ≤ 2*2^p
  limit : K ≤ 2^p

theorem budget (hp : 2 ≤ p) : Budget p (Select.slots p) := by
  refine ⟨by omega,?_,Select.slots_space p,?_⟩
  · have := Nat.mod_lt (2^p) (by omega : 0 < p)
    have := Nat.mod_add_div (2^p) p
    rw [Select.slots,mul_add,mul_one]
    omega
  · have := (Nat.mul_le_mul_left (Select.slots p) hp).trans (Select.slots_space p)
    omega

theorem inverse {f : Poly s} (ht : Recenter.Implements t.rows t.arg f d p) (hs : s ≤ p)
    (hb : Budget p K) (hm : m ≤ 2^p) :
    ‖avg (trial t s m (K:=K) (p:=p)) - (63/64)/(Calibration.eval f d)^m‖ ≤
      (12*(m:ℝ)+K+1)/2^(2^p) := by
  rw [expectation hb.positive hb.upper hm hb.limit,
    show (63/64:ℂ)/Calibration.eval f d ^ m =
      (63/64)*(1/Calibration.eval f d ^ m) by ring, ←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(63/64:ℂ)‖ ≤ 1)).trans
  rw [norm_sub_rev]
  exact Reciprocal.calibrated ht hs hb.positive hb.lower hm

end Sampling

end UnitaryQFT.Preprocessing.Wired
