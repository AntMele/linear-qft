import UnitaryQFT.Payloads.Parity

/-! The first field is encoded over the integers and reduced modulo two before combining the four columns. -/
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


def neg (E : Matrix K J ℤ) (x : Fields J K) :=
  negParity (entryBits (binaryOutput E x.1,x.2))

theorem neg_spec (E : Matrix K J ℤ) (S : Finset J) (U I : Finset K)
    (z : V K (s+1)) :
    sign (neg E (bitSet S,bitSet U,bitSet I,fun r => bit (z r) 0)) =
      signedTerm (E *ᵥ plane s S) U I z := by
  rw [entry_sign,neg,parity_spec]

def triple (q : Index K) := joinOrder (Code.flags q) (joinOrder (Code.flags q) (Code.flags q))

def fieldOrder (j : Index J) (q : Index K) :
    Pos (Fields J K) ≃ Fin (j.count+(q.count+(q.count+q.count))) :=
  joinOrder (Code.flags j) (triple q)

def signCode (j : Index J) (q : Index K) {E : Matrix K J ℤ} {net : Net J K}
    (hc : net.Prints E n) :
    Code (neg E) (14*j.count+266*n+2043*q.count+34) := by
  let c := (Pivots.binary j q hc).pre (u:=fun x : Fields J K => x.1)
    (r:=fun p => .inr (.inl p)) (fun _ _ => rfl) (Code.flags j)
  let d := Code.read (f:=fun x : Fields J K => x.2)
    (r:=fun p => .inr (.inr p)) (fun _ _ => rfl) (triple q)
  exact ((c.both d).thenDo (fieldOrder q q) (negateEntries q)).weaken (by omega)

end Payloads

end UnitaryQFT.Preprocessing.Wired
