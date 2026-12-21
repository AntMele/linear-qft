import UnitaryQFT.Pivots.Binary

/-! For a binary input, the transpose of the antisymmetric product is obtained by interchanging its two factors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}


def signals (C P : Matrix O J ℤ) (x : (J → Bool) × (O → Bool)) :=
  binaryOutput (randomMap C P x.2 - (randomMap C P x.2)ᵀ)ᵀ x.1

def signalCode (j : Index J) (o : Index O) {C P : Matrix O J ℤ} {c t : Net J O}
    (hc : c.Prints C a) (ht : t.Prints P b) :
    Code (signals C P) (2000*j.count+180*o.count+532*(a+b)) := by
  let z := (asWords j).pre (reads_left (J → Bool) (O → Bool)) (Code.flags j)
  have hz : Arguments.Valid 1 z.plan
      (fun x => Encoding.reduce 1 (plane 0 (activeSet x.1))) (13*j.count) :=
    ⟨z.correct,z.cost.mono (by omega)⟩
  let r : Read ((J → Bool) × (O → Bool)) (O → Bool) := fun i => .inr (Sum.inr i)
  have hr : Reads r Prod.snd := fun _ _ => rfl
  have hw := hz.skew hr ht hc j o
  let e : Code (fun x : (J → Bool) × (O → Bool) =>
        applyWords (randomMap P C x.2 - (randomMap P C x.2)ᵀ)
          (Encoding.reduce 1 (plane 0 (activeSet x.1))))
      ((2*(13*j.count)+266*(b+a)+872*j.count+90*o.count)*(1+1)) :=
    ⟨Arguments.antisymmetric j o 1 t c r z.plan,hw.computes,hw.cost⟩
  refine ((e.thenDo (j.bits 1) (asBits j)).same (v:=signals C P) ?_).weaken (by omega)
  intro x
  rw [outputs]
  simp only [signals,transpose_sub,random_transpose]

end Pivots

end UnitaryQFT.Preprocessing.Wired
