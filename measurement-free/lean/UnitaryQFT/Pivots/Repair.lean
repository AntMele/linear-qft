import UnitaryQFT.Pivots.Skew
import UnitaryQFT.Pivots.Choice
import UnitaryQFT.Pivots.Positions

/-! At the chosen preimage, flip the mask bit precisely when the requested row and the current row differ. At every other preimage copy the mask bit. -/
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

open scoped symmDiff

abbrev Update (J O : Type) := ((O → Bool) × (J → Bool)) × (J → Bool) × (O → Bool)

def updateOrder (j : Index J) (o : Index O) :
    Pos (Update J O) ≃ Fin ((o.count+j.count)+(j.count+o.count)) :=
  joinOrder (joinOrder (Code.flags o) (Code.flags j)) (joinOrder (Code.flags j) (Code.flags o))

def repair (x : Update J O) (o : O) :=
  x.2.2 o ^^ (x.1.1 o && (x.2.1 (p.send o) ^^ x.1.2 (p.send o)))

def repairEntry (o : O) : Code (fun x => p.repair x o) 91 := by
  let m := Code.wire (A:=Update J O) (Sum.inr (Sum.inr (o,())))
  let c := Code.wire (A:=Update J O) (Sum.inl (Sum.inl (o,())))
  let u := Code.wire (A:=Update J O) (Sum.inr (Sum.inl (p.send o,())))
  let v := Code.wire (A:=Update J O) (Sum.inl (Sum.inr (p.send o,())))
  exact m.xor (c.meet (u.xor v))

def repairCode (o : Index O) : Code p.repair (o.count*826) :=
  Code.vector o (v:=fun i x => p.repair x i) p.repairEntry

variable (v : (J → Bool) → O → Bool) (C : Matrix O J ℤ)

def inputs (x : (J → Bool) × (J → Bool) × (O → Bool)) : Update J O :=
  ((p.first (v x.1),signals C (repeatRows p.send) (x.1,x.2.2)),x.2)

theorem repair_eq (S T : Finset J) (w : O → Bool) :
    p.repair (p.inputs v C (bitSet S,bitSet T,w)) = p.change v C S T w := by
  funext o
  have he : signals C (repeatRows p.send) (bitSet S,w) (p.send o) = true ↔
      p.send o ∈ supp 1 ((randomMap C (repeatRows p.send) w -
        (randomMap C (repeatRows p.send) w)ᵀ)ᵀ *ᵥ plane 0 S) := by
    simp [signals,binaryOutput,bitSet,activeSet_bits]
  by_cases h : p.first (v (bitSet S)) o = true
  · have hi : p.send o ∈ p.rows v S := mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,((p.first_iff _ _).mp h).1⟩)
    simp only [repair,inputs,change,interchange,Equiv.coe_fn_mk,invert,h,pattern,marked,
      Bool.true_and,decide_eq_true_eq,mem_symmDiff,mem_inter,hi,and_true,← he]
    by_cases ht : p.send o ∈ T <;>
      cases signals C (repeatRows p.send) (bitSet S,w) (p.send o) <;>
      simp [bitSet,ht]
  · simp [repair,inputs,change,interchange,invert,h]

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
