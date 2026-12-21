import UnitaryQFT.Payloads.Pipeline

/-! The emitted circuit has the required clean block for every local product gate that is exact on the first axis. -/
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


variable {f : Pair s → ℂ} {u : Circuit (Shift s)} {m : ℕ}

noncomputable def target (f : Pair s → ℂ) :=
  batch (limit c.group i.count) M.G M.H (randomMap M.C (Matrices.P r h.nonempty))
    M.E (occupiedBy M h.nonempty) f

set_option maxHeartbeats 1800000 in
theorem pipeline_has (hu : Has u (diagonal f)) (hf : ∀ y, f (0,y) = 1) :
    Has (pipeline M h u) (target M h f) :=
  bundle_has (gatherCells r i.count c.positive) i (rowsOf r _) (maskOrder r _)
    (extraOrder r _) (mean_adjust M h.nonempty) M.G M.H M.E f hf
    (Nat.le_pow_clog (by decide : 1 < 2) s)
    (fun S hne _ => sufficient M c h S hne) (generated M h).correct
    (M.product_has h.nonempty hu)

def total (r : Reader) (n s k m : ℕ) :=
  bundleCost n (rowsOf r n).count (maskOrder r n).count (extraOrder r n).count
    (Nat.clog 2 s) (panels r n k) k (rowsOf r n).count s (work r n s k)
    (phaseFactor r m*n*(s+1))

theorem pipeline_size (hu : Size u (m*(s+1))) :
    Size (pipeline M h u) (total r i.count s c.group m) :=
  bundle_size i (rowsOf r _) (maskOrder r _) (extraOrder r _) (generated M h).cost
    (M.product_size h.nonempty hu)

open Calibration

set_option maxHeartbeats 1000000 in
theorem target_bound {B v : ℕ} {L : Calibration.Local s}
    (hv : L.Valid B a v) (hB : 0 < B) (hsize : (totalCap r:ℝ) ≤ B*density c.group)
    (hs : s ≤ B) :
    ‖target M h (response L) - ((3/4:ℂ)*L.mean ^ exponent r i.count) •
        diagonal (ideal : Input I s → ℂ)‖ ≤ 1/2^(B*(limit c.group i.count+1)) := by
  rw [target,limit_eq]
  exact M.accuracy h.nonempty hv c.low hB hsize hs _ (bottom M h.nonempty)

end Payloads

end UnitaryQFT.Preprocessing.Wired
