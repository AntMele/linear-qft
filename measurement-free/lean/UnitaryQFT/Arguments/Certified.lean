import UnitaryQFT.Arguments.Products
import UnitaryQFT.Encoding.Shrink

/-! Identify the scalar removed by the final calibration. The coefficient uses all primary and auxiliary rows, excluding the compensating pairs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

open Encoder
variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {s l m : ℕ}

open Calibration

variable {B a v : ℕ} {L : Calibration.Local s} {β : ℝ}
  (M : Matrices r i α η) (hn : 0 < i.count)

noncomputable def response (L : Calibration.Local s) (x : Pair s) := L.amplitude x.1 x.2

theorem response_eq (L : Calibration.Local s) : response L = Batch.localGate L.loss :=
  funext fun x => (local_eq L.entries L.den x).symm

theorem loss_zero (h : L.Valid B a v) (y : Word s) : L.loss (0,y) = 1 := by
  have he := congrFun (response_eq L) (0,y)
  simp only [response,Batch.localGate,zero_mul,χ_zero,one_mul] at he
  exact he.symm.trans (h.axis y).2

def exponent (r : Reader) (n : ℕ) := n+(rowsOf r n).count

theorem Matrices.accuracy (h : L.Valid B a v) (hβ : β ≤ α)
    (hB : 0 < B) (hsize : (totalCap r:ℝ) ≤ B * β) (hs : s ≤ B)
    (rows : Finset (Row r i.count) → Finset (Row r i.count))
    (hr : ∀ S, ∀ j ∈ rows S, j.2.1 = true) :
    ‖batch (Batch.cutoff β i.count) M.G M.H (randomMap M.C (Matrices.P r hn)) M.E rows
        (response L) - ((3/4:ℂ)*L.mean ^ exponent r i.count) •
        diagonal (ideal : Input I s → ℂ)‖ ≤ 1/2^(B*(Batch.cutoff β i.count + 1)) := by
  have hz (x : Batch.Pair s) : ‖L.loss x - 1‖ ≤ 1/(2:ℝ)^(16*B) :=
    (residual_error L.entries L.den x).trans_le (h.accuracy _ _)
  have he := (smaller_cutoff M.codes hβ).error (randomMap M.C (Matrices.P r hn))
    rows hr hB hsize hs L.loss (loss_zero h) (residual_norm h.contraction) hz
  have hj : Fintype.card (Groups (Rows r i.count)) = (rowsOf r i.count).count :=
    (rowsOf r i.count).card
  rw [response_eq,h.mean_eq,exponent]
  simpa only [Fintype.card_sum,i.card,hj,Rows,Row] using he

variable {C j p : ℕ} {T : Lists (side C p)} {w : Recenter.Output (side C p)}

theorem local_valid (h : Recenter.Verified C j p T w) :
    w.localPhase.Valid (2*Dyadic.wordWidth p) (multiplier C j * side C p)
      ((Calibration.rate C j+2)*(p+1)) := by
  rw [show w.localPhase = (tables C j p T).out.1 from congrArg Prod.fst h.original]
  exact h.base.local_block

theorem Matrices.calibrated (ht : T.Valid C) (h : Recenter.Verified C j p T w) :
    let U := products r i hn (side C p) (localList (side C p) j T.product)
    Size U (phaseFactor r (localFactor C j)*i.count*(side C p+1)) ∧
    Has U (diagonal fun z => sample M.G M.H M.C (Matrices.P r hn) M.E
      (response w.localPhase) z.2 z.1) := by
  obtain ⟨hg,hu,_⟩ := match_table ht h
  exact ⟨M.product_size hn (hg.mono (Nat.mul_le_mul_left _ (Nat.le_succ _))),
    M.product_has hn hu⟩

end Arguments

end UnitaryQFT.Preprocessing.Wired
