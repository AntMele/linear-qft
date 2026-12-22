import UnitaryQFT.Payloads.Mask
import UnitaryQFT.Payloads.Index
import UnitaryQFT.Payloads.Sign
import UnitaryQFT.Pivots.Change
import UnitaryQFT.Encoding.ControlPair

/-! The two control bits distinguish the main term, an accepted correction and rejection. An out-of-range index returns the main term. -/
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

variable (e : Cell J J K ↪ Fin n × Fin k)


abbrev Case (J O K : Type) (a n k s : ℕ) := Selection a n k × RawShift J O K s

def shiftOrder (j : Index J) (o : Index O) (q : Index K) (s : ℕ) :
    Pos (RawShift J O K s) ≃ Fin (o.count+(j.count*s+q.count*s)) :=
  joinOrder (Code.flags o) (joinOrder (j.bits s) (q.bits s))

def caseOrder (j : Index J) (o : Index O) (q : Index K) (a n k s : ℕ) :=
  joinOrder (Code.selectionOrder a n k) (shiftOrder j o q s)

def outputOrder (j : Index J) (o : Index O) (q : Index K) (s : ℕ) :
    Pos (Payload J O K s) ≃ Fin ((j.count*s+o.count)+q.count*s) :=
  joinOrder (joinOrder (j.bits s) (Code.flags o)) (q.bits s)

def col (t : I → Cell J J K) (x : Case J O K a n k s) := fun i =>
  columns e x.1.2.2 (t i)

def columnCode (i : Index I) (t : I → Cell J J K) :
    Code (col (O:=O) (a:=a) (s:=s) e t) (6*i.count) :=
  Code.read (r:=fun j => .inr (.inl (.inr (.inr ((e (t j.1)).1,(e (t j.1)).2,())))))
    (fun _ _ => rfl) (Code.flags i)

def enabled (x : Case J O K a n k s) :=
  x.1.1.1 && x.1.1.2 && decide (x.1.2.1.val < s)

def rejected (x : Case J O K a n k s) := x.1.1.1 && !x.1.1.2

def enableCode : Code (enabled (J:=J) (O:=O) (K:=K) (a:=a) (n:=n) (k:=k) (s:=s))
    (34000*(a+1)+7*a+90) := by
  let c := (Code.ltConst a s).pre (u:=fun x : Case J O K a n k s => x.1.2.1)
    (r:=fun p => .inr (.inl (.inr (.inl p)))) (fun _ _ => rfl) (wordOrder a)
  exact (((Code.wire (A:=Case J O K a n k s) (Sum.inl (.inl (.inl ())))).meet
    (Code.wire (A:=Case J O K a n k s) (Sum.inl (.inl (.inr ()))))).meet c).weaken (by omega)

def rejectCode : Code (rejected (J:=J) (O:=O) (K:=K) (a:=a) (n:=n) (k:=k) (s:=s)) 71 :=
  (Code.wire (A:=Case J O K a n k s) (Sum.inl (.inl (.inl ())))).meet
    (Code.wire (A:=Case J O K a n k s) (Sum.inl (.inl (.inr ())))).inv

def masks (x : Case J O K a n k s) := col e (fun i => Sum.inr (.inr (.inr i))) x
def marks (x : Case J O K a n k s) := col e (fun i => Sum.inr (.inr (.inl i))) x
def positions (x : Case J O K a n k s) := col e Sum.inl x
def values (x : Case J O K a n k s) := col e (fun i => Sum.inr (.inl i)) x

end Payloads

end UnitaryQFT.Preprocessing.Wired
