import UnitaryQFT.Probes.Test

/-! For a nonzero test, every selected pair was skipped and has distance at least 128 p. In the distant window its distance also exceeds the cutoff. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing Drawing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


namespace Window
variable (W : Window p)
noncomputable def sample (X Y : Streams) (z : Control m p) :=
  ∏ i, if z.1 i then W.effect X Y (z.2 i) else 1

theorem effect_eq (X Y : Streams) (z : Control m p) :
    W.test true X z * W.test false Y z / 2^debit z = W.sample X Y z := by
  unfold debit test sample
  rw [←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ha : z.1 i <;> simp [split]

theorem norm_test (pre : Bool) (X : Streams) (z : Control m p) :
    ‖W.test pre X z‖ ≤ 1 := by
  rw [test,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
  split
  · apply norm_ask
  · simp

theorem min_debit {X : Streams} {z : Control m p} (h : W.test true X z ≠ 0)
    (bound : ∀ x : Label p, W.allows x = true → k ≤ distance x) : k * active z ≤ debit z := by
  rw [active,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := prod_ne_zero_iff.mp h i (mem_univ i)
  by_cases hv : z.1 i
  · rw [if_pos hv,mul_one,if_pos hv]
    rw [if_pos hv] at hi
    exact bound _ (W.nonzero hi)
  · simp [hv]

theorem min_pair {X : Streams} {z : Control m p} (h : W.test true X z ≠ 0) :
    128*p * active z ≤ debit z :=
  W.min_debit h (fun _ hx => lower _ hx)

theorem min_far {X : Streams} {z : Control m p} (h : (globalPart p).test true X z ≠ 0) :
    cut p * active z ≤ debit z :=
  (globalPart p).min_debit h (fun _ hx => (distant hx).le)

end Window

end Probes

end UnitaryQFT.Preprocessing.Wired
