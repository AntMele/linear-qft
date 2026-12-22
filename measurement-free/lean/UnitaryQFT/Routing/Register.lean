import UnitaryQFT.Routing.SlotPhase

/-! Using the lookup answers in the slot circuit gives the required product whenever the total price is within the cutoff. -/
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

abbrev Answered (n p w s t : ℕ) := Ledger n p s t × Marks (Select.slots w)
def answeredPins (n p w s t : ℕ) := joinOrder (ledgerPins n p s t) (lineOrder (Select.slots w))

def viewSlot (s t : ℕ) (hw : Window c n p w) (i : Fin n) :
    Wires (Answered n p w s t) (Pixel p s t) := by
  let r := root (Answered n p w s t)
  exact (r.fst.fst.fst.idx i).pair (((r.fst.fst.snd.idx i).snd).pair
    ((r.fst.snd.idx i).pair (r.snd.idx (i.castLE hw.enough))))

noncomputable def slotProduct (hw : Window c n p w) (h b : ℕ) (x : Answered n p w s t) :=
  ∏ i, pixel h b ((viewSlot s t hw i).get x)

def registerCost := pixelCost+600

def registerBlock (hw : Window c n p w) (q : Ready p (s+t) h b d) :
    Block (slotProduct (s:=s) (t:=t) hw h b) (registerCost*(n*p)) := by
  let u := fun i : Fin n => (viewSlot s t hw i).act (pixelPins p s t) (pixelBlock q)
  refine (Routing.product (f:=fun i x => pixel h b ((viewSlot s t hw i).get x)) u).bound ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  have := q.grid
  have := q.large
  unfold registerCost
  ring_nf
  omega

def attach (c : Machine) (w h : ℕ) (x : Ledger n p s t) : Answered n p w s t :=
  (x,lookup c w h x)

theorem register_eq (hw : Window c n p w) (x : Ledger n p s t)
    (hd : Events.debit b x.1 x.2 ≤ 3*2^p) :
    slotProduct hw h b (attach c w h x) = Events.product h b x.1 x.2 := by
  refine prod_congr rfl fun i _ => ?_
  let z := (viewSlot s t hw i).get (attach c w h x)
  change (if x.1.1 i then (if (x.1.2 i).2.2 then conj (effectAt h b z)
    else effectAt h b z) else 1) = _
  by_cases hi : x.1.1 i
  · have he : effectAt h b z =
        response h b (x.1.2 i).2.1 (Lottery.select (x.2 i).1) (x.2 i).2 := by
      change (if inside (x.1.2 i).2.1 (x.2 i).2 then
        (if (x.2 i).1.1 then digitAmp (x.2 i).1.2.1 (lookup c w h x (i.castLE hw.enough))
        else base p (s+t) h b) else 0) = _
      by_cases hz : (x.2 i).1.1
      · rw [lookup_ok hw x hd i hi hz]
        simp only [response,Lottery.select,hz,if_true,token,digitAmp]
      · simp only [response,Lottery.select,hz,Bool.false_eq_true,if_false,token]
    rw [he]
    rfl
  · simp only [hi,Bool.false_eq_true,if_false]

end Routing

end UnitaryQFT.Preprocessing.Wired
