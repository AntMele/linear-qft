import UnitaryQFT.Slot.Locations

/-! The two tag bits already encode the phase exponent modulo four. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def toQuarter (p : ℕ) (i : Fin K) :
    Code (fun z : Slice K p => (↑(exponent (z.2 i).1) : Word 2)) 12 := by
  let f : Read (Slice K p) (Word 2) := fun j =>
    if j.val = 0 then .inr (.inr (i,.inl (.inl ())))
    else .inr (.inr (i,.inl (.inr ())))
  refine Code.read (r:=f) ?_ (wordOrder 2)
  intro z j
  change Fin 2 at j
  fin_cases j
  · change bit (↑(exponent (z.2 i).1) : Word 2) 0 = (z.2 i).1.1
    rcases (z.2 i).1 with ⟨b,v⟩
    cases b <;> cases v <;> rfl
  · change bit (↑(exponent (z.2 i).1) : Word 2) 1 = (z.2 i).1.2
    rcases (z.2 i).1 with ⟨b,v⟩
    cases b <;> cases v <;> rfl

def turnCode (p : ℕ) (i : Fin K) :
    Code (fun z : Slice K p => (↑(turn z i):Word 2)) (onCost p+4109) := by
  let f := selectBy (wordOrder 2) (active p i) (toQuarter p i) (number 0 2 (Slice K p))
  refine (f.same ?_).weaken (by omega)
  intro z
  simp [turn,apply_ite (Nat.cast : ℕ → Word 2)]

def quarter (K p : ℕ) : Code (fun z : Slice K p => (↑(phase z):Word 2))
    (cost K (onCost p+4109) 2) :=
  (tally (f:=fun i (z : Slice K p) => (↑(turn z i):Word 2)) (turnCode p)).same
    (fun z => tally_eq (turn z))

end Slot

end UnitaryQFT.Preprocessing.Wired
