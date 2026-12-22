import UnitaryQFT.Routing.Requests

/-! Wire all requests into a single digit lookup. The bound includes the unused positions in the larger table. -/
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
variable {c : Machine}

def slotQuery (n p w s t : ℕ) (i : Fin (Select.slots w)) :
    Code (fun z : Ledger n p s t => queries w z i) (2400*(p+w+1)) := by
  let r := root (Ledger n p s t)
  let f := Order.number 0 w (Ledger n p s t)
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    let x := (r.snd.idx j).fst
    let v := (r.fst.fst.idx j).flag.meet x.fst.flag
    let u := x.snd.snd.project (wordOrder _) (liftWidth p w)
    let e := Order.selectBy (wordOrder _) v u f
    let z := x.snd.fst.read tagPins
    refine (((fixed true _).both ((Order.number 0 w _).both (z.both e))).same ?_).weaken
      (by omega)
    intro x
    rw [queries,dif_pos hi]
    simp only [Nat.cast_zero]
    rfl
  · let z := (fixed false (Ledger n p s t)).both (fixed false _)
    refine (((fixed true _).both (f.both (z.both f))).same ?_).weaken (by omega)
    intro x
    rw [queries,dif_neg hi]
    simp only [Nat.cast_zero]
    rfl

def readCharge (c : Machine) := 150000 + Digits.constant c

set_option maxHeartbeats 650000 in
def lookupCode (h s t : ℕ) (hw : Window c n p w) :
    Code (lookup (n:=n) (p:=p) (s:=s) (t:=t) c w h)
      (readCharge c * 2^w) := by
  let a := Code.gather (Index.fin (Select.slots w)) (Digits.cellOrder w)
    (v:=fun i (z : Ledger n p s t) => queries w z i) (slotQuery n p w s t)
  let b := Digits.linear c (constants p (s+t) h) (Select.slots w) w 0 w
    (Select.cutoff w) (Select.quota w) (by simp) hw.table
  refine (a.thenDo (array _ (Digits.cellOrder w)) b).weaken ?_
  have hi := hw.more
  have ht := Nat.mul_le_mul_left (Select.slots w) hi
  have hs := Select.slots_space w
  simp only [Index.fin,readCharge,mul_add,add_mul,mul_one] at ht ⊢
  ring_nf at hs ht ⊢
  omega

end Routing

end UnitaryQFT.Preprocessing.Wired
