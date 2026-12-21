import UnitaryQFT.Payloads.Bundle
import UnitaryQFT.Pivots.Bounds

/-! The sampler, the sign computation and the three product layers use explicit wire orders. The matrices enter only in the proof of the emitted circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}

variable {c : Choice r α η} (M : Matrices r i α η) (h : Ready c i s)


abbrev Seed (r : Reader) (n s k : ℕ) :=
  Source (Row r n) (MaskBits r n) (Extra r n) (Nat.clog 2 s) (panels r n k) k (rowsOf r n).count s

def work (r : Reader) (n s k : ℕ) :=
  loadBudget (Nat.clog 2 s) (panels r n k) k (rowsOf r n).count (rowsOf r n).count
    (maskOrder r n).count (extraOrder r n).count s (changeBudget r n) (totalCap r*n)
    (sampleBudget r n s k)

def generated :
    Code (fun u : Seed r i.count s c.group => emit (gatherCells r i.count c.positive) s
      (limit c.group i.count) (occupiedBy M h.nonempty) M.E (adjust M h.nonempty) u)
      (work r i.count s c.group) :=
  load _ (rowsOf r _) (maskOrder r _) (extraOrder r _) (sampleCode M c h)
    M.extra (change:=adjust M h.nonempty) (setRows M h.nonempty)

def pipeline (u : Circuit (Shift s)) : Circuit (Input I s) :=
  bundle i (rowsOf r _) (maskOrder r _) (extraOrder r _) (generated M h).plan
    (products r i h.nonempty s u)

@[noinline, nospecialize] def runBatch (hm : Nonempty (Matrices r i α η)) (h : Ready c i s)
    (u : Circuit (Shift s)) : Circuit (Input I s) :=
  pipeline (Classical.choice hm) h u

end Payloads

end UnitaryQFT.Preprocessing.Wired
