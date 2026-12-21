import UnitaryQFT.Arguments.Conjunction

/-! A single mask bit controls every bit of its word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {I : Type} [Fintype I] [DecidableEq I]

def retain (e : Index I) (s : ℕ) : Plan ((I → Bool) × V I s) (V I s) :=
  conjunction (e.bits s) (fun j => (j.1,())) id

theorem retain_cost (e : Index I) (s : ℕ) :
    (retain e s).Cost (37*(e.count*s)) :=
  conjunction_cost (A:=I → Bool) (B:=V I s) (D:=V I s) (e.bits s) (fun j => (j.1,())) id

theorem retain_has (e : Index I) (s : ℕ) :
    (retain e s).Computes (fun z => mask z.1 z.2) := by
  apply conjunction_has
  rintro ⟨w,x⟩ ⟨i,j⟩
  change atBit (mask w x i) j = (w i && atBit (x i) j)
  cases h : w i <;> simp [mask,h]

end Arguments

end UnitaryQFT.Preprocessing.Wired
