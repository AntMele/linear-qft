import UnitaryQFT.Sandwich.Dimension

/-! The retained circuit is called once. The input and output diagonals reuse the same tag register and are separated by this call. -/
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

def additional (c : Compact.Machine) :=
  inputCost c + outputCost c + 9*(17+Checks.factor c)

def run (h : Omitted.Ready c₀ p) (hh : N = 2^p) (v : Circuit (Retain.WithShifts N)) :=
  runMasks (b:=tagWidth c₀ p) (tagPins c₀ p) (Omitted.input h hh).circuit v
    (Omitted.output h.plan hh).circuit

theorem size (h : Omitted.Ready c₀ p) (hh : N = 2^p)
    {v : Circuit (Retain.WithShifts N)} (hv : Size v g) :
    Size (run h hh v) (g + additional c₀*2^p) := by
  refine (run_size (b:=tagWidth c₀ p) (tagPins c₀ p) (Omitted.input h hh).cost hv
    (Omitted.output h.plan hh).cost).mono ?_
  have he := tag_le h.plan
  unfold additional
  ring_nf at he ⊢
  omega

theorem close (h : Omitted.Ready c₀ p) (hh : N = 2^p)
    {v : Circuit (Retain.WithShifts N)} {X : Sq (Retain.WithShifts N)} (hv : Close v X δ) :
    Close (run h hh v) (corrected h.plan X) (1/2^Quotients.limit p + δ) := by
  exact run_close (b:=tagWidth c₀ p) (tagPins c₀ p) (Omitted.input h hh).works
    (fun z => before_norm h.plan _ _) hv (Omitted.output h.plan hh).works

theorem correct (h : Omitted.Ready c₀ p) (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    {Φ : Angle (q*r)} {X : Sq (Word (q*r))} (hX : ‖X‖ ≤ 1) {v : Circuit (Retain.WithShifts (q*r))}
    (hv : Close v (multiplex (Taylor.localPart Φ X)) δ) :
    Close (run h hp v) (multiplex (correctedTerm Φ (UnitaryQFT.residual q r) X))
      (1/2^Quotients.limit p + δ + 1/2^(2^p)) := by
  obtain ⟨W,hw',hd⟩ := close h hp hv
  exact ⟨_,hw',(norm_sub_le_norm_sub_add_norm_sub W _ _).trans
    (add_le_add hd (operator_error h.plan hp hw Φ hX))⟩

end Sandwich

end UnitaryQFT.Preprocessing.Wired
