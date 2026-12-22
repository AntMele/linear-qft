import UnitaryQFT.Checks.Length

/-! The input pass computes both distance sums in the same integer register width. The upper bound on this sum uses the number of active labels and allows arbitrary rejected labels. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


def amountCost (c : Compact.Machine) := 7*factor c + Panels.distanceCost c + 221000000

theorem casts (z : Data c p) :
    (↑(Panels.amount (Panels.load c (near z))) + ↑(Distant.amount (far z)) : Word (Probes.counter p)) =
      ↑(charges z) :=
  (Nat.cast_add _ _).symm

def nearCode (h : Aligned.Ready c p) :
    Code (fun z : Data c p => (↑(Panels.amount (Panels.load c (near z))) : Word (Probes.counter p)))
      (7*lowWidth c p + Panels.distanceCost c*2^p) :=
  (localWires c p).project (Panels.inputOrder c p) (Panels.distanceCode h)

def farCode (h : Aligned.Ready c p) :
    Code (fun z : Data c p => (↑(Distant.amount (far z)) : Word (Probes.counter p)))
      (7*Distant.pitch p + 220000000*2^p) :=
  (globalWires c p).project (Distant.inputOrder p) (Distant.distanceCode h)

def chargeCode (h : Aligned.Ready c p) :
    Code (fun z : Data c p => (↑(charges z):Word (Probes.counter p))) (amountCost c*2^p) := by
  refine (((nearCode h).plus (farCode h)).same casts).weaken ?_
  · have hx := low_le h
    have hy := Distant.pitch_le h
    have hp := Nat.lt_two_pow_self (n:=p)
    unfold amountCost Probes.counter Slot.width
    ring_nf at hx hy ⊢
    omega

theorem charges_lt (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) :
    charges (data X x z) < 2^Probes.counter p := by
  have hn := (limits h hx hf X z).trans (Nat.mul_le_mul_right _
    (hx.trans (Sampling.budget h.blocks.positive).limit))
  rw [←pow_add] at hn
  exact hn.trans_lt (Nat.pow_lt_pow_right (by decide)
    (by unfold Probes.counter Slot.width;omega))

end Checks

end UnitaryQFT.Preprocessing.Wired
