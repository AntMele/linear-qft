import UnitaryQFT.Sandwich.Mean

/-! On accepted choices, each of the three factors multiplying an input amplitude has norm at most one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

open Checks Payment

theorem prob_norm {c : Compact.Machine} (z : Data c p) (a : Angles p) :
    ‖probability z a‖ ≤ 1 := by
  apply Crossing.avg_norm _ _ zero_le_one
  intro u
  split <;> simp

theorem before_norm {c : Compact.Machine} (h : Aligned.Ready c p)
    (X : BitPairs.Streams) (z : Tags c p) : ‖Payment.before h X z‖ ≤ 1 := by
  simp only [Payment.before]
  split
  · split
    next ht =>
      have hu := (Bool.and_eq_true_iff.mp ht).1
      obtain ⟨_,hk,hy⟩ := canonical h z.2.1 hu
      rw [norm_mul,norm_mul,hy]
      exact mul_le_one₀ (mul_le_one₀ (Checks.norm_test _ _) (norm_nonneg _) (prob_norm _ _))
        (norm_nonneg _) (expression_norm h hk)
    next => simp
  · simp

end Sandwich

end UnitaryQFT.Preprocessing.Wired
