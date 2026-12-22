import UnitaryQFT.Pivots.Eligible

/-! A three-bit word records the first occupied group. The third bit is also set for the empty set, where the encoder output vanishes. -/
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


def present (r : Index R) (i : Fin 3) :
    Code (fun x : Groups R → Bool => decide (∃ v, x (i,v) = true)) (70000*(r.count+1)) := by
  let c := Code.noneSet (Arguments.group r) (v:=fun v (x:Groups R → Bool) => x (i,v))
    (fun v => Code.wire (A:=Groups R → Bool) ((i,v),()))
  refine (c.inv.same (v:=fun x => decide (∃ v, x (i,v) = true)) ?_).weaken ?_
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp
  · simp only [Arguments.group,Index.prod]
    omega

def tag (i : Fin 3) : Code (fun z : Bool × Bool =>
    decide (i = (if z.1 then (0 : Fin 3) else if z.2 then 1 else 2))) 100 := by
  let u := Code.wire (A:=Bool × Bool) (Sum.inl ())
  let v := Code.wire (A:=Bool × Bool) (Sum.inr ())
  by_cases h : i = 0
  · subst i
    refine (u.weaken (m:=100) (by decide)).same ?_
    rintro ⟨(_|_),(_|_)⟩ <;> rfl
  · by_cases hi : i = 1
    · subst i
      refine ((u.inv.meet v).weaken (m:=100) (by decide)).same ?_
      rintro ⟨(_|_),(_|_)⟩ <;> rfl
    · have h₂ : i = 2 := by omega
      subst i
      refine ((u.inv.meet v.inv).weaken (m:=100) (by decide)).same ?_
      rintro ⟨(_|_),(_|_)⟩ <;> rfl

def encodeTag (r : Index R) (i : Fin 3) :
    Code (fun x : Groups R → Bool => decide (i = firstGroup (activeSet x)))
      (141000*(r.count+1)) := by
  let u := (present r 0).both (present r 1)
  refine ((u.thenDo Code.bitsTwo (tag i)).weaken (m:=141000*(r.count+1)) (by omega)).same ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [firstGroup,activeSet,mem_filter,mem_univ,true_and,decide_eq_true_eq]

def groupCode (r : Index R) :
    Code (groupBits (R:=R)) (3810000*(r.count+1)) := by
  refine ((Code.vector (Index.fin 3) (v:=fun i (x:Groups R → Bool) =>
    decide (i = firstGroup (activeSet x))) (encodeTag r)).same
    (v:=groupBits) ?_).weaken (by simp only [Index.fin]; omega)
  intro x
  funext i
  simpa only [bits_activeSet] using (groupBits_eq (activeSet x) i).symm

end Pivots

end UnitaryQFT.Preprocessing.Wired
