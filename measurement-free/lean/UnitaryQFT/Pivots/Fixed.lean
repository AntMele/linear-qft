import UnitaryQFT.Pivots.Enabled
import UnitaryQFT.Pivots.Change
import UnitaryQFT.Pivots.Room
import UnitaryQFT.Arguments.Certified

/-! The repetition map in the printed circuit uses ordinary remainders. Quotients address the preimages, so no search over rows is required. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}


def slots (r : Reader) := 2*cap r

theorem slots_pos (r : Reader) : 1 ≤ slots r := by unfold slots cap; omega

def residues (r : Reader) {n : ℕ} (hn : 0 < n) :
    Route (Range r n) (Rows r n) (slots r) :=
  Route.modulo (by unfold span; omega) ((output_le r (by unfold span; omega)).trans_eq (by
    unfold slots; ring))

def edges (r : Reader) {n : ℕ} (hn : 0 < n) :=
  (residues r hn).tripled

variable (M : Matrices r i α η) (hn : 0 < i.count)

noncomputable def occupiedBy := (edges r hn).rows (eligible M.A)

noncomputable def adjust := (edges r hn).change (eligible M.A) M.C

theorem mean_adjust : PivotMean M.C (Matrices.P r hn) (occupiedBy M hn) (adjust M hn) :=
  (edges r hn).conditional_mean _ _ (valid_pivots M.A (residues r hn))

theorem bottom (S : Finset (Row r i.count)) (u : Row r i.count) (h : u ∈ occupiedBy M hn S) :
    u.2.1 = true := on_bottom M.A S (residues r hn) u h

def rawEdges (r : Reader) (n : ℕ) :=
   48*span r n+3*(cap r*(2*span r n))+5*Encoder.output r (2*span r n)

def eligibleBudget (r : Reader) (n : ℕ) :=
   3820000*(span r n+1)+1500*Encoder.output r (2*span r n)+266*rawEdges r n

def rowBudget (r : Reader) (n : ℕ) :=
  (maskOrder r n).count+eligibleBudget r n+320000*(rowsOf r n).count*(slots r+1)

def changeBudget (r : Reader) (n : ℕ) :=
  eligibleBudget r n + 2100*(rowsOf r n).count +
    322000*(maskOrder r n).count*(slots r+1)+532*(rawEdges r n+(maskOrder r n).count)

def markInputs : Code (eligible M.A) (eligibleBudget r i.count) :=
  enabled (Index.fin _) (Index.fin _) M.left_prints

def readRows : Code (rowIndicators (occupiedBy M hn)) (rowBudget r i.count) :=
  (edges r hn).computeRows (rowsOf r _) (maskOrder r _) (markInputs M)

def setRows : Code (fun x : Route.Request (Row r i.count) (MaskBits r i.count) =>
    adjust M hn (activeSet x.1) (activeSet x.2.1) x.2.2) (changeBudget r i.count) :=
  (edges r hn).makeChange (rowsOf r _) (maskOrder r _) M.left_prints (Matrices.right_prints hn)
    (markInputs M)

end Pivots

end UnitaryQFT.Preprocessing.Wired
