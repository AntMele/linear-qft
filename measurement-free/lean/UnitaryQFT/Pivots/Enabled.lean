import UnitaryQFT.Pivots.Group
import UnitaryQFT.Pivots.Positions

/-! The group tag and all encoder outputs can be computed independently. A mask retains the outputs of the selected group. -/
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


def groupMask (o : Index O) :
    Code (fun x : (Fin 3 → Bool) × (ThreeRows O → Bool) =>
      fun i => x.1 (tri O i).1 && x.2 i) ((Arguments.tripled o).count*466) :=
  Code.vector (Arguments.tripled o) (v:=fun i (x:(Fin 3 → Bool) × (ThreeRows O → Bool)) =>
    x.1 (tri O i).1 && x.2 i) (fun i =>
    (Code.wire (A:=(Fin 3 → Bool) × (ThreeRows O → Bool)) (Sum.inl ((tri O i).1,()))).meet
      (Code.wire (A:=(Fin 3 → Bool) × (ThreeRows O → Bool)) (Sum.inr (i,()))))

def enabled (r : Index R) (o : Index O) {A : Matrix O (Encoding.Group R) ℤ}
    {c : Net (Groups R) (ThreeRows O)} (hc : c.Prints (allGroups A) a) :
    Code (eligible A) (3820000*(r.count+1)+1500*o.count+266*a) := by
  let v := (groupCode r).both (binary (Encoder.groupIndex r) (Arguments.tripled o) hc)
  let e := joinOrder (Code.lineOrder 3) (Code.flags (Arguments.tripled o))
  refine (v.thenDo e (groupMask o)).weaken ?_
  simp only [Encoder.groupIndex,Arguments.tripled,Index.prod,Index.sum,Index.fin]
  omega

namespace Route

variable (p : Route O J d) {v : (J → Bool) → O → Bool}

def computeRows (j : Index J) (o : Index O) (c : Code v b) :
    Code (rowIndicators (p.rows v)) (o.count+b+320000*j.count*(d+1)) := by
  refine (c.thenDo (Code.flags o) (p.activeCodeAll j)).same ?_
  intro x
  change imageBits p.send (v x) = bitSet (p.rows v (activeSet x))
  rw [rows,bits_activeSet]
  rfl

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
