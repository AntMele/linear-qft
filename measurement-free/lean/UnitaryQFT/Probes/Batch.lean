import UnitaryQFT.Probes.Hit

/-! We test every active slot in one window and add its exponent to the common precision counter. The phase tests and the counter use the same flags and labels. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing Drawing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


abbrev Control (m p : ℕ) := Bits m × Tags m p
abbrev Reply (m p : ℕ) := Control m p × Bits m
def ctrlPins (m p : ℕ) := joinOrder (lineOrder m) (arr (labelPins p) m)
def replyPins (m p : ℕ) := joinOrder (ctrlPins m p) (lineOrder m)
def slot (z : Control m p) (i : Fin m) := (z.1 i,z.2 i)
def active (z : Control m p) := ∑ i, if z.1 i then 1 else 0
def debit (z : Control m p) := ∑ i, if z.1 i then distance (z.2 i) else 0

def counter (p : ℕ) := Slot.width (p+5)

theorem debitBound (z : Control m p) : debit z ≤ active z * 2^p := by
  rw [active,sum_mul]
  refine sum_le_sum fun i _ => ?_
  cases hi : z.1 i <;> simp [distance_le]

def oneCharge (i : Fin m) (p : ℕ) :
    Code (fun z : Control m p =>
      (↑(if z.1 i then distance (z.2 i) else 0):Word (counter p))) (100000*(p+1)) := by
  let z := Wires.root (Control m p)
  let a := (z.fst.idx i).flag
  let b := (z.snd.idx i).project (labelPins p) (distanceCode p)
  refine ((Slot.chooseWord a b (counter p) 0).same ?_).weaken (by unfold counter Slot.width;omega)
  intro x
  simp only [distance_val,add_zero]
  rfl

def debitCode (m p : ℕ) :
    Code (fun z : Control m p => (↑(debit z) : Word (counter p)))
      (1100000*(m+1)*(p+1)) := by
  refine ((Slot.tally (f:=fun i (z : Control m p) =>
    (↑(if z.1 i then distance (z.2 i) else 0):Word (counter p)))
    (fun i => oneCharge i p)).same (fun z => Slot.tally_eq _)).weaken ?_
  unfold Slot.cost counter Slot.width
  ring_nf
  omega

namespace Window
variable (W : Window p)

noncomputable def response (pre : Bool) (x : Reply m p) :=
  ∏ i, W.cell pre (slot x.1 i,x.2 i)

noncomputable def test (pre : Bool) (X : Streams) (x : Control m p) :=
  ∏ i, if x.1 i then W.ask pre X (x.2 i) else 1

def responseBlock (h : Aligned.Ready c p) (m : ℕ) (pre : Bool) :
    Block (W.response (m:=m) pre) (m*(11000000*(p+1))) := by
  let r := Wires.root (Reply m p)
  let t (i : Fin m) := ((r.fst.fst.idx i).pair (r.fst.snd.idx i)).pair (r.snd.idx i)
  exact Routing.product (f:=fun i (z : Reply m p) => W.cell pre (slot z.1 i,z.2 i))
    (fun i => ((t i).act (cellPins p) (W.cellBlock h pre)).bound (by omega))

theorem response_eq (pre : Bool) (hs : W.s ≤ 2^b) (ht : W.t ≤ 2^b)
    (v : Aligned.Views w) (z : Control m p) :
    W.response pre (z,lookup pre b v z.2) = W.test pre (streams v) z := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hv : W.allows (z.2 i)
  · simp only [cell,slot,hit pre hs ht v z.2 i hv,ask]
  · simp [cell,slot,ask,factor,hv]

end Window

end Probes

end UnitaryQFT.Preprocessing.Wired
