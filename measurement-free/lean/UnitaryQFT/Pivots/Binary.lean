import UnitaryQFT.BitPlans.Sampler
import UnitaryQFT.Encoding.RowBits

/-! Over one-bit registers a printed integer linear map computes the binary encoder. The same conversion applies to the antisymmetric map. -/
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


private theorem bool_one (b : Bool) : bit (if b then (1:Word 1) else 0) 0 = b := by
  cases b <;> decide

theorem parity (a : ℤ) : bit (a : Word 1) 0 = decide (¬ (2:ℤ) ∣ a) := by
  have hd : ((a : Word 1) = 0) ↔ (2:ℤ) ∣ a := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  have hv : (a : Word 1).val < 2 := ZMod.val_lt _
  rw [bit,Nat.testBit_zero,Nat.mod_eq_of_lt hv]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← hd,← ZMod.val_eq_zero]
  omega

def asWords (i : Index I) :
    Code (fun x : I → Bool => reduce 1 (plane 0 (activeSet x))) (6*i.count) := by
  let r : Read (I → Bool) (V I 1) := fun j => .inr (j.1,())
  refine (Code.read (r:=r) (f:=fun x : I → Bool => reduce 1 (plane 0 (activeSet x)))
    ?_ (i.bits 1)).weaken (by simp)
  rintro x ⟨j,t⟩
  change Fin 1 at t
  rw [at_array,at_word,show t = 0 from Subsingleton.elim _ _]
  change bit _ 0 = x j
  simpa [Encoding.reduce,plane,activeSet,apply_ite (Int.cast : ℤ → Word 1)] using bool_one (x j)

def asBits (j : Index J) :
    Code (fun x : V J 1 => fun y => bit (x y) 0) (6*j.count) :=
  Code.read (r:=fun p => .inr (p.1,(0:Fin 1))) (fun _ _ => rfl) (Code.flags j)

theorem outputs (A : Matrix J I ℤ) (x : I → Bool) :
    (fun j => bit ((applyWords A (reduce 1 (plane 0 (activeSet x)))) j) 0) = binaryOutput A x := by
  funext j
  rw [← apply_reduce,Encoding.reduce,parity]
  simp [binaryOutput,bitSet,supp]

def binary (i : Index I) (j : Index J) {A : Matrix J I ℤ} {c : Net I J}
    (hc : c.Prints A n) :
    Code (binaryOutput A) (7*i.count+266*n+7*j.count) := by
  let t : Code (applyWords A (s:=1)) (133*n*(1+1)) :=
    ⟨c.go 1,(Arguments.direct hc 1).computes,(Arguments.direct hc 1).cost⟩
  let v := ((asWords i).thenDo (i.bits 1) t).thenDo (j.bits 1) (asBits j)
  exact (v.same (outputs A)).weaken (by omega)

end Pivots

end UnitaryQFT.Preprocessing.Wired
