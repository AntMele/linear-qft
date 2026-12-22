import UnitaryQFT.Omitted.Projection

/-! The window circuit supplies the shifted words and the count circuit supplies the active lengths. The input and output tests read the same labels. -/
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

def toData (pre : Bool) (z : Space c N p) : Data c p :=
  data (ViewBits.stream pre z.1) (proposal z.2.2.1).1 z.2.2.2.1

def readCost (c : Compact.Machine) := 5100 + projectionCost c + 6*Checks.factor c

def dataCode (h : Aligned.Ready c p) (pre : Bool) (hh : N = 2^p) :
    Code (toData (c:=c) (N:=N) (p:=p) pre) (readCost c*2^p) := by
  let z := Wires.root (Space c N p)
  let a := z.fst.project (shiftPins N) (ViewBits.generate h pre hh)
  let b := z.snd.snd.snd.fst.read (b:=labelWidth c p) (labelOrder c p)
  refine (a.both ((listCode h N).both b)).weaken ?_
  have hn := label_le h
  unfold readCost
  ring_nf at hn ⊢
  omega

def testCost (c : Compact.Machine) :=
  9*readCost c + Checks.expense c + (11+Checks.factor c)

def windowBlock (h : Aligned.Ready c p) (pre : Bool) (hh : N = 2^p) :
    Block (fun z : Space c N p => Checks.test pre (toData pre z)) (testCost c*2^p) := by
  refine ((testBlock h pre).pull (b:=dataWidth c p) (dataOrder c p) (dataCode h pre hh)).bound ?_
  have hn := data_le h
  unfold testCost
  ring_nf at hn ⊢
  omega

def outputCost (c : Compact.Machine) := 76*testCost c + 800000000

def output (h : Aligned.Ready c p) (hh : N = 2^p) :
    Block (fun z : Space c N p => Payment.after (ViewBits.stream false z.1) z.2)
      (outputCost c*2^p) := by
  let a := (windowBlock h false hh).guard (a:=spaceWidth c N p) (pins c N p) (switch c N p)
  refine (a.same ?_).bound ?_
  · intro z
    simp only [decide_eq_true_eq,Payment.after,toData]
  · have := Nat.lt_two_pow_self (n:=p)
    unfold outputCost
    ring_nf
    omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
