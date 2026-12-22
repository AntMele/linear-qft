import UnitaryQFT.Sandwich.Masks
import UnitaryQFT.Sandwich.First
import UnitaryQFT.Classical.NormTest

/-! For each common shift the two diagonal circuits multiply a matrix entry by the sampled phase. For unequal shifts both matrices have zero entries. -/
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

open Payment
variable {c₀ : Compact.Machine} {N : ℕ}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

noncomputable section

def start (h : Aligned.Ready c₀ p) (z : Omitted.Space c₀ N p) :=
  Payment.before h (ViewBits.stream true z.1) z.2
def finish (z : Omitted.Space c₀ N p) :=
  Payment.after (ViewBits.stream false z.1) z.2

def corrected (h : Aligned.Ready c₀ p) (X : Sq (Retain.WithShifts N)) :=
  expectation (masked (start h) finish X)

theorem entry (h : Aligned.Ready c₀ p) (X : Sq (Retain.WithShifts N))
    (y x : Word N) (b a : Shift N) :
    corrected h X (y,b) (x,a) =
      scalar h (BitPairs.input a x) (BitPairs.outputBits b y) * X (y,b) (x,a) := by
  exact average_entry (start h) finish X (y,b) (x,a)

theorem entry_error (h : Aligned.Ready c₀ p) (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (Φ : Angle (q*r)) {X : Sq (Word (q*r))} (hX : ‖X‖ ≤ 1) (y x : Retain.WithShifts (q*r)) :
    ‖(corrected h (multiplex (Taylor.localPart Φ X)) -
      multiplex (correctedTerm Φ (UnitaryQFT.residual q r) X)) y x‖ ≤ 4/(2:ℝ)^(16*2^p) := by
  obtain ⟨y,b⟩ := y
  obtain ⟨x,a⟩ := x
  rw [Matrix.sub_apply,entry]
  simp only [multiplex,Matrix.of_apply]
  by_cases he : b = a
  · subst b
    rw [if_pos rfl,if_pos rfl,Taylor.corrected_identity,Matrix.smul_apply,smul_eq_mul,
      Taylor.correct,Matrix.of_apply,←mul_assoc,←sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((entry_le_op _ y x).trans (Taylor.localPart_norm Φ hX a))).trans (scalar_bound h hp hw a x y)
  · rw [if_neg he,if_neg he,mul_zero,sub_zero,norm_zero]
    positivity

end

end Sandwich

end UnitaryQFT.Preprocessing.Wired
