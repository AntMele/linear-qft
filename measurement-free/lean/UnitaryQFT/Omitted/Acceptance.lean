import UnitaryQFT.Omitted.Probability
import UnitaryQFT.Omitted.Read

/-! We apply the averaged test to the input words and their labels. The flag guarantees that all distance and digit counters fit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

variable {N : ℕ}

def controlCost (c : Compact.Machine) :=
  9*(readCost c+42) + paymentCost c + (18+Checks.factor c)

noncomputable def acceptance (z : Space c N p) : ℂ :=
  paidAverage (toData true z,z.2.2.2.2)

def acceptanceBlock (h : Ready c p) (hh : N = 2^p) :
    Block (acceptance (c:=c) (N:=N) (p:=p)) (controlCost c*2^p) := by
  let z := Wires.root (Space c N p)
  let a := z.snd.snd.snd.snd.read (anglePins p)
  let b := (dataCode h.plan true hh).both a
  refine ((testCoins h).pull (b:=inputWidth c p) (inputPins c p) b).bound ?_
  have hi := input_le h.plan
  have ha := angle_le h.plan
  unfold controlCost
  ring_nf at hi ha ⊢
  omega

theorem acceptance_eq (h : Aligned.Ready c p) (z : Space c N p)
    (hz : Payment.allowed h z.2.2.1 = true) :
    acceptance z = probability (toData true z) z.2.2.2.2 := by
  obtain ⟨hu,hf⟩ := Bool.and_eq_true_iff.mp hz
  have hx := (canonical h z.2.2.1 hu).2.1
  exact paid_eq h hx hf (ViewBits.stream true z.1) z.2.2.2.1 z.2.2.2.2

end Omitted

end UnitaryQFT.Preprocessing.Wired
