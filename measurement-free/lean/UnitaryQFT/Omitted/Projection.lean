import UnitaryQFT.Omitted.Places

/-! We compute the list of multiplicities from the same random choices on either side of the comparison. The first pass also checks the count and the space allotted to distant pairs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

variable {N : ℕ}

def passResult (z : Result p) := z.1 && Distant.fits z.2.1
def checkResult (h : Aligned.Ready c p) : Code (passResult (p:=p)) (1000000*2^p) := by
  let z := Wires.root (Result p)
  let a := z.snd.fst.project (countOrder p) (Distant.fitsCode h)
  refine (z.fst.flag.meet a).weaken ?_
  have := count_le h
  have := Nat.lt_two_pow_self (n:=p)
  omega

def projectionCost (c : Compact.Machine) := makeCost c + 1100000

def checkCode (h : Aligned.Ready c p) (N : ℕ) :
    Code (fun z : Space c N p => Payment.allowed h z.2.2.1) (projectionCost c*2^p) := by
  refine ((makeCode h N).thenDo (b:=resWidth p) (resPins p) (checkResult h)).weaken ?_
  unfold projectionCost
  rw [add_mul]
  have := res_le h
  omega

def listCode (h : Aligned.Ready c p) (N : ℕ) :
    Code (fun z : Space c N p => (proposal z.2.2.1).1) (projectionCost c*2^p) := by
  let z := Wires.root (Result p)
  refine ((makeCode h N).thenDo (b:=resWidth p) (resPins p) (z.snd.fst.read (countOrder p))).weaken ?_
  unfold projectionCost
  rw [add_mul]
  have := res_le h
  have := count_le h
  omega

def denominatorCode (h : Aligned.Ready c p) (N : ℕ) :
    Code (fun z : Space c N p => (proposal z.2.2.1).2) (projectionCost c*2^p) := by
  let z := Wires.root (Result p)
  let a := z.snd.snd.read (arr (wordOrder p) (Select.slots p))
  refine ((makeCode h N).thenDo (b:=resWidth p) (resPins p) a).weaken ?_
  unfold projectionCost
  rw [add_mul]
  have := res_le h
  have := Select.slots_space p
  omega

def switch (c : Compact.Machine) (N p : ℕ) :
    Code (fun z : Space c N p => decide (z.2.1 = 0)) 140000 :=
  ((Wires.root (Space c N p)).snd.fst.project (wordOrder 3) (isZero 3)).weaken (by decide)

end Omitted

end UnitaryQFT.Preprocessing.Wired
