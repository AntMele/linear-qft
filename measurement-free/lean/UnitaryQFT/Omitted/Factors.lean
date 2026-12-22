import UnitaryQFT.Omitted.Read
import UnitaryQFT.Omitted.Control

/-! The multiplicity list specifies the factorial denominators. The approximation guarantee for this diagonal circuit is uniform, including words subsequently rejected. -/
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

def factorCost (c : Compact.Machine) := 9*projectionCost c + Quotients.constantCost c + 2

def factors (h : Ready c p) (N : ℕ) :
    Wide.Net (fun z : Space c N p => Quotients.expression c (proposal z.2.2.1).2)
      (1/2^Quotients.limit p) (factorCost c*2^p) := by
  let a := Quotients.generate c (le_trans (by decide) h.plan.large) h.precision
  refine Wide.Net.bound (Tiles.address a (arr (wordOrder p) (Select.slots p))
    (denominatorCode h.plan N)) le_rfl ?_
  have hs := Select.slots_space p
  unfold factorCost
  ring_nf at hs ⊢
  omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
