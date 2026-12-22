import UnitaryQFT.Digits.Requests

/-! Circuits for both addresses and the tests for out-of-range digits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


def cellOrder (p : ℕ) : Pos (Cell p) ≃ Fin (1+(p+(2+p))) :=
  joinOrder boolOrder (joinOrder (wordOrder p) (joinOrder bitsTwo (wordOrder p)))

def degree (p : ℕ) : Code (fun x : Cell p => x.2.1) (6*p) :=
  Code.read (r:=fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun _ _ => rfl) (wordOrder p)

def location (p : ℕ) : Code (fun x : Cell p => x.2.2.2) (6*p) :=
  Code.read (r:=fun j => Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) (fun _ _ => rfl) (wordOrder p)

def isHead (p : ℕ) : Code (fun x : Cell p => x.1) 6 :=
  Code.read (r:=fun _ => Sum.inr (Sum.inl ())) (fun _ _ => rfl) boolOrder

def hdr (p : ℕ) : Code (fun x : Cell p => header (x.1,x.2.2.1)) 18 := by
  let r : Read (Cell p) (Word 3) := fun j =>
    if j.val = 0 then .inr (.inr (.inr (.inl (.inr ())))) else
    if j.val = 1 then .inr (.inr (.inr (.inl (.inl ())))) else .inr (.inl ())
  refine Code.read (r:=r) ?_ (wordOrder 3)
  rintro ⟨b,x,⟨v,u⟩,y⟩ j
  change Fin 3 at j
  have hx := unpacked (b,v,u)
  unfold unpack at hx
  obtain ⟨hb,hv,hu⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
  fin_cases j
  · exact hu
  · exact hv
  · exact hb

def payloadCode (p a b : ℕ) :
    Code (payload (p:=p) a b) (2200*(p+a+b+1)) := by
  let x := (degree p).map (widened p a) (wordOrder p) (wordOrder a)
  let y := (location p).map (widened p b) (wordOrder p) (wordOrder b)
  let both := (x.both y).map (read_join a b) (joinOrder (wordOrder a) (wordOrder b)) (wordOrder (a+b))
  let z := (location p).map (widened p (a+b)) (wordOrder p) (wordOrder (a+b))
  exact (selectBy (wordOrder (a+b)) (isHead p) both z).weaken (by omega)

def addressCode (p a b : ℕ) :
    Code (address (p:=p) a b) (2300*(p+a+b+1)) :=
  (((hdr p).both (payloadCode p a b)).map (read_join 3 (a+b))
    (joinOrder (wordOrder 3) (wordOrder (a+b))) (wordOrder (3+(a+b)))).weaken (by omega)

def coversCode (p a b : ℕ) :
    Code (covers (p:=p) a b) (103000*(p+1)) := by
  let e := wordOrder p
  let j := (degree p).thenDo e (ltConst p (2^a))
  let h := (location p).thenDo e (ltConst p (2^b))
  let y := (location p).thenDo e (ltConst p (2^(a+b)))
  exact ((isHead p).choose (j.meet h) y).weaken (by omega)

end Digits

end UnitaryQFT.Preprocessing.Wired
