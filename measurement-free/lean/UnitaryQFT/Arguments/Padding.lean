import UnitaryQFT.Arguments.Summands

/-! The low bits of an aligned word are zero. No arithmetic circuit is required to align a row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A I J O K : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  {s n m a b d : ℕ}

def padWire (k s : ℕ) (j : Fin s) : Bool ⊕ Fin k :=
  if s-k ≤ j.val then
    if h : j.val-(s-k) < k then .inr ⟨_,h⟩ else .inl false
  else .inl false

theorem padWire_read (k s : ℕ) : Reads (A:=Word k) (B:=Word s) (padWire k s)
    (fun x => scaled s k x.val) := by
  intro x j
  change Fin s at j
  have he : bit (scaled s k x.val) j =
      (decide (s-k ≤ j.val) && bit x (j.val-(s-k))) := by
    have hh : scaled s k x.val = ↑(x.val * 2^(s-k) : ℕ) := by
      simp [scaled,mul_comm]
    rw [hh, bit_cast _ j.isLt, Nat.testBit_mul_two_pow]; rfl
  by_cases h : s-k ≤ j.val
  · by_cases hi : j.val-(s-k) < k
    · simpa [padWire,h,hi] using he
    · simpa [padWire,h,hi,bit_high x (le_of_not_gt hi)] using he
  · simpa [padWire,h] using he

def padRows (k s : ℕ) : Read (V I k) (V I s) := fun j =>
  Sum.elim Sum.inl (fun u => .inr (j.1,u)) (padWire k s j.2)

theorem padRows_read (k s : ℕ) : Reads (padRows (I:=I) k s) (align s) := by
  rintro x ⟨i,j⟩
  have hh := padWire_read k s (x i) j
  change atBit (scaled s k (x i).val) j = _
  rw [hh]
  simp only [padRows]
  cases padWire k s j <;> rfl

end Arguments

end UnitaryQFT.Preprocessing.Wired
