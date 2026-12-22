import UnitaryQFT.Slot.Result

/-! The same uniform registers supply the order, indices, degrees, digit choices and both prefix tests. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def drawWidth (K p : ℕ) :=
  6 + (p + (K*p + (K*p + (K*digitWidth p + coinWidth p))))

def drawOrder (K p : ℕ) : Pos (Sampling.Draw K p) ≃ Fin (drawWidth K p) :=
  let e := arr (wordOrder p) K
  joinOrder (wordOrder _) (joinOrder (wordOrder p)
    (joinOrder e (joinOrder e (joinOrder (arr (digitOrder p) K) (coinOrder p)))))

def stateOrder (K p : ℕ) : Pos (State K p) ≃ Fin (2+sourceWidth K p) :=
  joinOrder bitsTwo (sourceOrder K p)

def stream (z : Sampling.Draw K p) : Pick K p := (z.2.1,z.2.2.2.1)

def rowRead (K p : ℕ) : Read (Sampling.Draw K p) (Pick K p) :=
  Sum.elim (fun j => .inr (.inr (.inl j))) (fun j => .inr (.inr (.inr (.inr (.inl j)))))

theorem stream_reads (K p : ℕ) : Reads (rowRead K p) stream := by
  rintro _ (i|i) <;> rfl

def checkCost (K p : ℕ) := 7*6+34000*(6+1)+(7*pickWidth K p+sortedCost K p)

def checkCode (m K p : ℕ) :
    Code (fun z : Sampling.Draw K p => (decide (z.1 = 0),sorted m (z.2.1,z.2.2.1)))
      (checkCost K p) := by
  let c := (isZero 6).pre (u:=fun z : Sampling.Draw K p => z.1)
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (wordOrder 6)
  let d := (sortedCode m K p).pre (u:=fun z : Sampling.Draw K p => (z.2.1,z.2.2.1))
    (r:=Sum.elim (fun j => .inr (.inr (.inl j))) (fun j => .inr (.inr (.inr (.inl j)))))
    (by rintro _ (i|i) <;> rfl) (pickOrder K p)
  exact c.both d

def choiceCost (K p : ℕ) :=
  checkCost K p+(6*pickWidth K p+
    (7*pickWidth K p+cost K (price p) (width p)+6*(K*digitWidth p)) + 6*coinWidth p)

def choiceCode (m K p : ℕ) :
    Code (choose (K:=K) (p:=p) m) (choiceCost K p) := by
  let a := Code.read (stream_reads K p) (pickOrder K p)
  let n := (requiredCode K p).pre (stream_reads K p) (pickOrder K p)
  let d := Code.read (f:=fun z : Sampling.Draw K p => z.2.2.2.2.1)
    (r:=fun j => .inr (.inr (.inr (.inr (.inr (.inl j)))))) (fun _ _ => rfl)
    (arr (digitOrder p) K)
  let u := Code.read (f:=fun z : Sampling.Draw K p => z.2.2.2.2.2)
    (r:=fun j => .inr (.inr (.inr (.inr (.inr (.inr j)))))) (fun _ _ => rfl) (coinOrder p)
  exact (checkCode m K p).both ((a.both (n.both d)).both u)

end Slot

end UnitaryQFT.Preprocessing.Wired
