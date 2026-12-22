import UnitaryQFT.Routing.Eligible

/-! Count the bits used to select the rows, their degrees and the factors in each cubic term. -/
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

def surcharge (p : ℕ) (u : Label k) :=
  (if u.isSome then Lottery.bits k + (p+1) else 0) + extra u

theorem surcharge_sum (p : ℕ) (y : Form m k) :
    (∑ i, surcharge p (y i)) + (p+1) = Lottery.fee (p+1) y + overhead y := by
  rw [Lottery.fee,mul_add,mul_one,←add_assoc (Lottery.bits k * _),←add_mul,Lottery.overhead]
  simp only [surcharge,sum_add_distrib,Gaps.pop,Lottery.chosen,mul_sum,mul_ite,mul_one,mul_zero]
  ac_rfl

def skipCode (k w : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => (skipped (tickets (decode z) i) : Word w))
      (50000*(w+k+2)) := by
  let c := Order.selectBy (wordOrder w) (yesCode k i) (Order.number 0 w _) (Order.number 1 w _)
  refine (c.same ?_).weaken (by omega)
  intro z
  simp only [skipped,apply_ite Nat.cast]

set_option maxHeartbeats 600000 in
def rowCode (k p : ℕ) :
    Code (fun z : Descriptor k => (surcharge p (decode z) : Word (width p)))
      (1000000*(p+k+2)) := by
  let w := width p
  let u := skipCode k w
  let v := ((u 0).plus (u 1)).plus (u 2)
  let a := Order.selectBy (wordOrder w) (cubicCode k) v (Order.number 1 w _)
  let h := (Order.number (Lottery.bits k+(p+1)) w _).plus a
  refine ((Order.selectBy (wordOrder w) (selectedCode k) h (Order.number 0 w _)).same ?_).weaken
    (by dsimp only [w,width];omega)
  intro z
  cases decode z with
  | none => simp [surcharge,Lottery.extra]
  | some y =>
    cases y with
    | inl j => simp [surcharge,Lottery.extra]
    | inr x => simp [surcharge,Lottery.extra,tickets]

def surchargeCode (m k p : ℕ) :
    Code (fun z : Rows m k =>
      (↑(Lottery.fee (p+1) (form z) + overhead (form z)) : Word (width p)))
      (9500000*((m+1)*(p+k+2))) := by
  let r := root (Rows m k)
  let a := sumCode (f:=fun i (z : Rows m k) => surcharge p (decode (z i)))
    (fun i => (r.idx i).project (header k) (rowCode k p))
  refine ((a.plus (Order.number (p+1) _ _)).same ?_).weaken
    (by unfold Slot.cost width;ring_nf;omega)
  intro z
  rw [←surcharge_sum,←Nat.cast_add]
  rfl

end Routing

end UnitaryQFT.Preprocessing.Wired
