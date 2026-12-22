import UnitaryQFT.Digits.Provide

/-! The circuit prepares the addresses, reads both tables and suppresses requests beyond the padded rows. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


def width (m a b : ℕ) := 2^a+(m+m*a) + (2^b+m*b)

def layout (m a b : ℕ) : Pos (Select.Tables m a b) ≃ Fin (width m a b) :=
  joinOrder (Select.longOrder m a) (Select.inputOrder (2^b) m b)

def keep (m : ℕ) :
    Code (fun z : Marks m × Marks m => fun i => z.1 i && z.2 i) (m*(9*51+7)) := by
  let f (i : Fin m) := wire (A:=Marks m × Marks m) (Sum.inl (i,()))
  let g (i : Fin m) := wire (A:=Marks m × Marks m) (Sum.inr (i,()))
  exact vector (Index.fin m) (v:=fun i (z : Marks m × Marks m) => z.1 i && z.2 i)
    (fun i => (f i).meet (g i))

def bill (c : Machine) (m p s w r : ℕ) :=
  (m+m) + (m*(930000*(p+1)) + (width m (3+(s+w)) (3+(r+r)) +
    supplyCost m p s w r + Select.hybridFactor c * 2^(3+(s+w)))) + m*(9*51+7)

def program (c : Machine) (t : Data) (m p s w r k : ℕ)
    (h : Select.Ready c m (3+(s+w)) (3+(r+r)) k) :
    Code (answers (m:=m) (p:=p) c t s w r k) (bill c m p s w r) := by
  let a := supply t m p s w r
  let b := Select.sampler c m (3+(s+w)) (3+(r+r)) k h
  let f := a.thenDo (layout m (3+(s+w)) (3+(r+r))) b
  exact ((validList m p s w).both f).thenDo (joinOrder (lineOrder m) (lineOrder m)) (keep m)

end Digits

end UnitaryQFT.Preprocessing.Wired
