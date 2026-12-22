import UnitaryQFT.Sandwich.Entries

/-! Only the scalar approximation is converted from an entrywise estimate to an operator estimate. The errors in the diagonal circuits and the retained transform remain operator errors. -/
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

theorem lifts {N : ℕ} (hN : 0 < N) :
    (Fintype.card (Retain.WithShifts N):ℝ) * (4/(2:ℝ)^(16*N)) ≤ 1/2^N := by
  have he : Fintype.card (Retain.WithShifts N) = 2^(3*N) := by
    change Fintype.card (Word N × Word N × Word N) = _
    rw [Fintype.card_prod,Fintype.card_prod,card_word,←pow_add,←pow_add]
    congr 1
    omega
  rw [he,Nat.cast_pow,Nat.cast_ofNat,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,show (4:ℝ) = 2^2 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem operator_error (h : Aligned.Ready c₀ p) (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (Φ : Angle (q*r)) {X : Sq (Word (q*r))} (hX : ‖X‖ ≤ 1) :
    ‖corrected h (multiplex (Taylor.localPart Φ X)) -
      multiplex (correctedTerm Φ (UnitaryQFT.residual q r) X)‖ ≤ 1/(2:ℝ)^(2^p) := by
  refine (op_le_entries (by positivity) (entry_error h hp hw Φ hX)).trans ?_
  rw [hp]
  exact lifts (by positivity)

end Sandwich

end UnitaryQFT.Preprocessing.Wired
