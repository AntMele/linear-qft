import UnitaryQFT.Payloads.Keep

/-! Write the auxiliary words by taking a conjunction on each bit. A disabled correction clears the entire array. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}


def rowOrder (q : Index K) (s : ℕ) :
    Pos (Rows K s) ≃ Fin (1+(s+(q.count+q.count*s))) :=
  joinOrder boolOrder (joinOrder (Code.lineOrder s) (joinOrder (Code.flags q) (q.bits s)))

def maskCode (q : Index K) (s : ℕ) :
    Code (keepRows (K:=K) (s:=s)) (1463*(q.count*s)) := by
  let f := fun (l : K × Fin s) (x : Rows K s) =>
    (x.1 && x.2.1 l.2 && !x.2.2.1 l.1) && bit (x.2.2.2 l.1) l.2
  let i := q.prod (Index.fin s)
  let c : ∀ l, Code (f l) 161 := fun l =>
    let g := Code.wire (A:=Rows K s) (Sum.inl ())
    let a := Code.wire (A:=Rows K s) (Sum.inr (.inl (l.2,())))
    let b := Code.wire (A:=Rows K s) (Sum.inr (.inr (.inl (l.1,()))))
    let d := Code.wire (A:=Rows K s) (Sum.inr (.inr (.inr (l.1,l.2))))
    ((g.meet a).meet b.inv).meet d
  let w := fun y : K × Fin s → Bool => fun i => (bitsEquiv s).symm fun j => y (i,j)
  let r : Read (K × Fin s → Bool) (V K s) := fun j => .inr (j,())
  have hr : Reads r w := fun y j => congrFun ((bitsEquiv _).apply_symm_apply _) j.2
  refine ((Code.vector i (v:=f) c).map hr (Code.flags i) (q.bits s)).weaken ?_
  have hi : i.count = q.count*s := rfl
  rw [hi]; omega

abbrev Switch (O : Type) := Bool × (O → Bool) × (O → Bool)

def switch (x : Switch O) := if x.1 then x.2.1 else x.2.2

def switchOrder (o : Index O) := joinOrder boolOrder (joinOrder (Code.flags o) (Code.flags o))

def switchCode (o : Index O) : Code (switch (O:=O)) (o.count*(9*221+7)) := by
  refine (Code.vector o (n:=221) (v:=fun i (x : Switch O) =>
    if x.1 then x.2.1 i else x.2.2 i) ?_).same ?_
  · intro i
    exact (Code.wire (A:=Switch O) (Sum.inl ())).choose
      (Code.wire (A:=Switch O) (Sum.inr (.inl (i,()))))
      (Code.wire (A:=Switch O) (Sum.inr (.inr (i,()))))
  · intro x; unfold switch; split <;> simp_all

end Payloads

end UnitaryQFT.Preprocessing.Wired
