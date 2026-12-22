import UnitaryQFT.Arguments.Copies

/-! The input order and the fixed neighbor program determine every intermediate width. Residue classes specify the fan-in of the repetition map. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

open Encoder

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Rows (r : Reader) (n : ℕ) := Fin (span r n)
abbrev Domain (r : Reader) (n : ℕ) := Encoding.Group (Rows r n)
abbrev Range (r : Reader) (n : ℕ) := Fin (Encoder.output r (2*span r n))
abbrev MaskBits (r : Reader) (n : ℕ) := ThreeRows (Range r n)

def columnOrder (r : Reader) (n : ℕ) : Index (Domain r n) := group (Index.fin _)

def maskOrder (r : Reader) (n : ℕ) : Index (MaskBits r n) := tripled (Index.fin _)

def cross (r : Reader) (n : ℕ) : Net (Domain r n) (Range r n) :=
  Encoder.build r (columnOrder r n)

def cycle (r : Reader) {n : ℕ} (hn : 0 < n) (x : Range r n) : Rows r n :=
  ⟨x.val % span r n,Nat.mod_lt _ (by unfold span; omega)⟩

def compute (r : Reader) (i : Index I) (hn : 0 < i.count) (s l : ℕ) (u : Circuit (Shift s)) :
    Circuit (RandomSource I (Row r i.count) (MaskBits r i.count) (Extra r i.count) s l) :=
  let n := i.count
  phase i (rowsOf r n) (maskOrder r n) (Index.fin _) s l (first r i)
    (three (Index.fin _) (Index.fin _) (cross r n))
    (repeatNet (Index.fin _) (cycle r hn)) (second r n) u

theorem dimension_bound (r : Reader) {n : ℕ} (hn : 0 < n) :
    let a := span r n
    let l := Encoder.output r (2*a)
    let w := totalCap r*n
    a ≤ w ∧ 2*a ≤ w ∧ (rowsOf r n).count ≤ w ∧ Encoder.output r (rowsOf r n).count ≤ w ∧
      l ≤ w ∧ cap r*(2*a) ≤ w ∧ n ≤ w := by
  intro a l w
  have hh := rowCount r hn
  have ht : (rowsOf r n).count ≤ w := by
    refine hh.2.trans ?_
    unfold w totalCap
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he : cap r * (rowsOf r n).count ≤ w := by
    unfold w totalCap
    rw [mul_assoc]
    exact Nat.mul_le_mul (by omega) hh.2
  have hw : (rowsOf r n).count = 3*(2*a) := rfl
  have hu : cap r*(2*a) ≤ w := (Nat.mul_le_mul_left _ (by omega)).trans he
  exact ⟨by omega,by omega,ht,(output_le r (by omega)).trans he,
    (output_le r (by omega)).trans hu,hu,by omega⟩

def phaseFactor (r : Reader) (m : ℕ) := (27100+m)*84*totalCap r

end Arguments

end UnitaryQFT.Preprocessing.Wired
