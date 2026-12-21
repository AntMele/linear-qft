import UnitaryQFT.Pivots.Route

/-! To find the first active slot the circuit tests the slots with lower addresses. Their number is bounded by the repetition factor. -/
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

namespace Route

variable (p : Route O J d)

def probeCode (j : J) (k : Fin d) : Code (fun x => p.probe x j k) 6 := by
  unfold probe
  cases h : p.find j k with
  | none => exact Code.fixed false (O → Bool)
  | some o => exact Code.wire (A:=O → Bool) (o,())

def before (o : O) (k : Fin d) :
    Code (fun x => decide (k < p.rank o) && p.probe x (p.send o) k) 51 :=
  (Code.fixed (decide (k < p.rank o)) (O → Bool)).meet (p.probeCode (p.send o) k)

def firstCode (o : O) : Code (fun x => p.first x o) (35000*(d+1)) := by
  let c := Code.noneSet (Index.fin d)
    (v:=fun k x => decide (k < p.rank o) && p.probe x (p.send o) k) (p.before o)
  refine (((Code.wire (A:=O → Bool) (o,())).meet c).same (v:=fun x => p.first x o)
    ?_).weaken (by simp only [Index.fin]; omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [first,Bool.and_eq_false_imp]

def chosen (o : Index O) : Code p.first (320000*o.count*(d+1)) := by
  refine (Code.vector o (v:=fun i x => p.first x i) p.firstCode).weaken ?_
  ring_nf; omega

def activeCode (j : J) :
    Code (fun x => imageBits p.send x j) (35000*(d+1)) := by
  let c := Code.noneSet (Index.fin d) (v:=fun k x => p.probe x j k) (p.probeCode j)
  refine (c.inv.same (v:=fun x => imageBits p.send x j) ?_).weaken
    (by simp only [Index.fin]; omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [imageBits,activeSet,bitSet,mem_image,hit]
  constructor
  · rintro ⟨_,u,h,g,_⟩; exact ⟨u,h,g⟩
  · rintro ⟨u,h,g⟩; exact ⟨_,u,h,g,rfl⟩

def activeCodeAll (j : Index J) :
    Code (imageBits p.send) (320000*j.count*(d+1)) := by
  refine (Code.vector j (v:=fun i x => imageBits p.send x i) p.activeCode).weaken ?_
  ring_nf; omega

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
