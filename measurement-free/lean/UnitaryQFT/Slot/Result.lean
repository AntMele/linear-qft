import UnitaryQFT.Slot.CountCode

/-! Verify the size tests and digit checks, then read the prefix and return the phase modulo four. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def probeCost (K p : ℕ) :=
  let b := 7+p
  (b+coinWidth p) + (7*queryWidth K p +
    (b+(b+b)+countCost K p+Unary.size p b) + 6*coinWidth p) + 400000*2^b

def probeCode (hb : K ≤ 2^p) :
    Code (probe (K:=K) (p:=p)) (probeCost K p) := by
  let e := wordOrder (7+p)
  let a := (countCode hb).thenDo (joinOrder e (joinOrder e e)) (Unary.lengthCode p (7+p))
  let c := a.pre (u:=@Prod.fst (Query K p) (Sampling.Test (Sampling.reserve p)))
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (queryOrder K p)
  let d := Code.read (f:=@Prod.snd (Query K p) (Sampling.Test (Sampling.reserve p)))
    (r:=fun j => .inr (.inr j)) (fun _ _ => rfl) (coinOrder p)
  exact (c.both d).thenDo (joinOrder e (coinOrder p)) (Unary.passCode (7+p))

def resultCost (K p g : ℕ) :=
  7*queryWidth K p + (validCost K p + hitCost K p g + 39) + probeCost K p + 39 +
    (7*sliceWidth K p + cost K (onCost p+4109) 2)

@[inline] def resultCode {f : Reader K p} (hb : K ≤ 2^p) (c : Code f n) :
    Code (result f) (resultCost K p n) := by
  let h := ((validCode hb).meet (hitCode c)).pre (u:=fun z : Source K p => z.1)
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (queryOrder K p)
  let d := (quarter K p).pre (u:=fun z : Source K p => z.1.2)
    (r:=fun j => .inr (.inl (.inr j))) (fun _ _ => rfl) (sliceOrder K p)
  exact (h.meet (probeCode hb)).both d

end Slot

end UnitaryQFT.Preprocessing.Wired
