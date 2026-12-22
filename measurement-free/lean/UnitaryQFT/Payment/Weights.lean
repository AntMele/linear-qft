import UnitaryQFT.Payment.Orders
import UnitaryQFT.Payment.Truncate

/-! The input test, the denominator and the output test each have norm at most one on accepted multiplicities. Replacing the probability by its untruncated value thus preserves the scalar error bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

abbrev Extras (c : Compact.Machine) (p : ℕ) := Labels c p × Angles p
abbrev Pairing (p : ℕ) := Dims p × Denoms p

noncomputable section

def contribution (X Y : Streams) (v : Pairing p) (e : Extras c p) : ℂ :=
  Checks.test true (data X v.1 e.1) * probability (data X v.1 e.1) e.2 *
    Quotients.expression c v.2 * Checks.test false (data Y v.1 e.1)

def ideal (X Y : Streams) (v : Pairing p) (e : Extras c p) : ℂ :=
  (7*2^refund v.1*Quotients.expression c v.2) *
    (Checks.draw X Y v.1 e.1 * Circle.contribution (digitRequest v.1 e.2))

theorem difference (X Y : Streams) (v : Pairing p) (e : Extras c p) :
    contribution X Y v e - ideal X Y v e =
      Checks.test true (data X v.1 e.1) *
      (probability (data X v.1 e.1) e.2 - target (data X v.1 e.1) e.2) *
      Quotients.expression c v.2 * Checks.test false (data Y v.1 e.1) := by
  unfold contribution ideal target Checks.draw
  change _ = _ * (_ - (7*2^refund v.1 / 2^charges (data X v.1 e.1) *
    Circle.contribution (digitRequest v.1 e.2))) * _ * _
  ring

set_option maxHeartbeats 600000 in
theorem error (h : Aligned.Ready c p) {v : Pairing p}
    (hx : degree v.1 ≤ Select.slots p) (hp : 0 < degree v.1)
    (hy : v.2 = correct (Select.slots p) v.1)
    (hf : Distant.fits v.1 = true) (X Y : Streams) (e : Extras c p) :
    ‖contribution X Y v e - ideal X Y v e‖ ≤ (1:ℝ)/2^Quotients.limit p := by
  rw [difference]
  by_cases ht : Checks.test true (data X v.1 e.1) = 0
  · rw [ht,zero_mul,zero_mul,zero_mul,norm_zero]
    positivity
  have he := accuracy (data X v.1 e.1) e.2 (enough h hx hp hf ht e.2) (sum_lt_meter h hx hf X e.1 e.2)
  have hc : ‖Quotients.expression c v.2‖ ≤ 1 := by rw [hy];exact expression_norm h hx
  rw [norm_mul,norm_mul,norm_mul]
  simpa only [one_mul,mul_one] using
    mul_le_mul (mul_le_mul (mul_le_mul (Checks.norm_test true (data X v.1 e.1)) he (norm_nonneg _)
      zero_le_one) hc (norm_nonneg _) (by positivity)) (Checks.norm_test false (data Y v.1 e.1))
        (norm_nonneg _) (by positivity)
end

end Payment

end UnitaryQFT.Preprocessing.Wired
