import UnitaryQFT.Multiplicity.Counts
import UnitaryQFT.Multiplicity.Truncate

/-! Scan the gaps once, reject a positive group with zero count, and set all unmarked counts to zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


abbrev Records (g p : ℕ) := Gaps.Result g p × ListOf g p
def record (z : Random g p) : Records g p := (Gaps.run z.1,z.2)

def randomPins (g p : ℕ) :=
  joinOrder (joinOrder (wordOrder p) (arr (wordOrder p) g)) (arr (wordOrder p) g)

def recordPins (g p : ℕ) :=
  joinOrder (joinOrder (wordOrder p) (Code.flags (Index.fin g))) (arr (wordOrder p) g)

def recordCode (g p : ℕ) : Code (record (g:=g) (p:=p)) (700000*(g+1)*(p+1)) := by
  let r := Wires.root (Random g p)
  let a := r.fst.project (joinOrder (wordOrder p) (arr (wordOrder p) g)) (Gaps.code g p)
  exact (a.both (r.snd.read (arr (wordOrder p) g))).weaken (by ring_nf;omega)

def localFlag (p : ℕ) (i : Fin g) :
    Code (fun z : Records g p => allow (z.1.2 i) (z.2 i)) (35000*(p+1)) := by
  let r := Wires.root (Records g p)
  let t := (r.snd.idx i).project (wordOrder p) (isZero p)
  refine ((((r.fst.snd.idx i).flag.meet t).inv).same ?_).weaken (by omega)
  intro x
  change (!(x.1.2 i && decide (x.2 i = 0))) = allow (x.1.2 i) (x.2 i)
  cases hv : x.1.2 i <;> simp [allow]

def localAmount (p : ℕ) (i : Fin g) :
    Code (fun z : Records g p => amount (z.1.2 i) (z.2 i)) (3000*(p+1)) := by
  let r := Wires.root (Records g p)
  refine ((selectBy (wordOrder p) (r.fst.snd.idx i).flag (r.snd.idx i).word
    (number 0 p (Records g p))).same ?_).weaken (by omega)
  intro x
  change (if x.1.2 i then x.2 i else (↑(0:ℕ) : Word p)) = _
  simp [amount]

def sampleCode (g p : ℕ) : Code (fun z : Random g p => (accept z,sample z))
    (1300000*(g+1)*(p+1)) := by
  let z := Wires.root (Records g p)
  let a := z.fst.fst.project (wordOrder p) (isZero p)
  let b := every (Index.fin g) (v:=fun i (z : Records g p) => allow (z.1.2 i) (z.2 i))
    (localFlag p)
  let t := gather (Index.fin g) (wordOrder p)
    (v:=fun i (z : Records g p) => amount (z.1.2 i) (z.2 i)) (localAmount p)
  exact ((recordCode g p).thenDo (recordPins g p) ((a.meet b).both t)).weaken
    (by simp only [Index.fin];ring_nf;omega)

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
