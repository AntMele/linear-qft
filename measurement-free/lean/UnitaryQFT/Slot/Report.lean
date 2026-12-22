import UnitaryQFT.Slot.Choice
import UnitaryQFT.Slot.Agree

/-! The all-zero flag gives the constant term. Otherwise two bits supply the phase and the remaining bit records rejection. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def flagsOrder : Pos Flags ≃ Fin 5 :=
  joinOrder bitsTwo (joinOrder boolOrder (wordOrder 2))

theorem resolve (x : Word 2) (pass : Bool) :
    Series.flag pass x.val = ((!pass,bit x 1),bit x 0) := by
  have hx : x.val < 4 := ZMod.val_lt _
  simp only [Series.flag,bit,Nat.testBit_eq_decide_div_mod_eq]
  interval_cases he : x.val <;> rfl

def reportCode : Code report 6500 := by
  let a := Code.read (f:=fun z : Flags => z.1.1) (r:=fun _ => .inr (.inl (.inl ())))
    (fun _ _ => rfl) boolOrder
  let b := Code.read (f:=fun z : Flags => z.1.2) (r:=fun _ => .inr (.inl (.inr ())))
    (fun _ _ => rfl) boolOrder
  let h := Code.read (f:=fun z : Flags => z.2.1) (r:=fun _ => .inr (.inr (.inl ())))
    (fun _ _ => rfl) boolOrder
  let f (i : Fin 2) := Code.read (f:=fun z : Flags => bit z.2.2 i.val)
    (r:=fun _ => .inr (.inr (.inr i))) (fun _ _ => rfl) boolOrder
  let t := (((b.meet h).inv).both (f 1)).both (f 0)
  let c := fixed false Flags
  let q := selectBy Series.flagOrder a t ((c.both c).both c)
  refine (q.same ?_).weaken (by decide)
  intro x
  rw [report,resolve]
  rfl

def flagCost (K p g : ℕ) :=
  2+sourceWidth K p+choiceCost K p +
    (5+(6*2+(7*sourceWidth K p+resultCost K p g))+6500)

@[inline] def verified {f : Reader K p} (m : ℕ) (hb : Budget p K) (c : Code f n) :
    Code (label m f) (flagCost K p n) := by
  let a := Code.read (r:=fun j => .inr (.inl j))
    (f:=fun z : State K p => z.1) (fun _ _ => rfl) bitsTwo
  let d := (resultCode hb.limit c).pre (u:=fun z : State K p => z.2)
    (r:=fun j => .inr (.inr j)) (fun _ _ => rfl) (sourceOrder K p)
  exact (choiceCode m K p).thenDo (stateOrder K p)
    ((a.both d).thenDo flagsOrder reportCode)

end Slot

end UnitaryQFT.Preprocessing.Wired
