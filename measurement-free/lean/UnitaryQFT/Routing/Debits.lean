import UnitaryQFT.Routing.Eligible

/-! Compute the total price and the number of bits consumed in the occupied slots. Empty slots contribute zero to both sums. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


open Wires

abbrev Ledger (n p s t : ℕ) := Jobs n p s t × Rolls n p s t
def ledgerPins (n p s t : ℕ) := joinOrder (jobPins n p s t) (rollPins n p s t)

def priceCode (k p b : ℕ) :
    Code (fun z : Choice p => (Strips.price k b (Lottery.select z) : Word (width p)))
      (14000*(p+2)) := by
  let r := root (Choice p)
  let a := r.snd.snd.project (wordOrder p) (liftWidth p (width p))
  let v := (Order.number (delay p k + 1) (width p) _).plus a
  refine ((Order.selectBy (wordOrder _) r.fst.flag v (Order.number b _ _)).same ?_).weaken
    (by unfold width;omega)
  rintro ⟨sel,i⟩
  cases sel
  · rfl
  · change (↑(delay p k + 1) + (i.2.val : Word (width p))) =
      (↑(delay p k + (i.2.val + 1)) : Word (width p))
    rw [←Nat.cast_add,add_right_comm,add_assoc]

def drawsCode (p : ℕ) :
    Code (fun z : Choice p => (Strips.coins p (Lottery.select z) : Word (width p)))
      (14000*(p+2)) := by
  let r := root (Choice p)
  refine ((Order.selectBy (wordOrder (width p)) r.fst.flag
    (Order.number (p+3) _ _) (Order.number 1 _ _)).same ?_).weaken (by unfold width;omega)
  rintro ⟨sel,i⟩
  cases sel <;> rfl

@[inline] def occupied (n s t : ℕ) {f : Choice p → ℕ}
    (c : Code (fun z => (f z : Word (width p))) (14000*(p+2))) :
    Code (fun x : Ledger n p s t =>
      (↑(∑ i, if x.1.1 i then f (x.2 i).1 else 0) : Word (width p)))
      (350000*((n+1)*(p+2))) := by
  let r := root (Ledger n p s t)
  let q (i : Fin n) := (r.snd.idx i).fst.project (pickPins p) c
  refine (sumCode (f:=fun i (x : Ledger n p s t) => if x.1.1 i then f (x.2 i).1 else 0)
    (g:=30000*(p+2)) (fun i => ?_)).weaken (by unfold Slot.cost width;ring_nf;omega)
  refine ((Order.selectBy (wordOrder (width p)) (r.fst.fst.idx i).flag (q i)
    (Order.number 0 _ _)).same ?_).weaken (by unfold width;omega)
  intro x
  rw [apply_ite Nat.cast]
  rfl

def totalPrice (n p s t b : ℕ) :
    Code (fun x : Ledger n p s t => (Events.debit b x.1 x.2 : Word (width p)))
      (350000*((n+1)*(p+2))) :=
  occupied (f:=fun z => Strips.price (s+t) b (Lottery.select z)) n s t (priceCode (s+t) p b)

def totalDraws (n p s t : ℕ) :
    Code (fun x : Ledger n p s t => (draws x.1 x.2 : Word (width p)))
      (350000*((n+1)*(p+2))) :=
  occupied (f:=fun z => Strips.coins p (Lottery.select z)) n s t (drawsCode p)

end Routing

end UnitaryQFT.Preprocessing.Wired
