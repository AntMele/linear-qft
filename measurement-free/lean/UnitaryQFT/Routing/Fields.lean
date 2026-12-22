import UnitaryQFT.Routing.Check

/-! Extract the degree and presence flag from each position. The two unused factors of a linear term always have degree zero. -/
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

def recordCode (k : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => Lottery.put (tickets (decode z) i)) (40000*(k+2)) := by
  let r := root (Descriptor k)
  let c := r.snd.project (bitPins k) (canonCode k)
  let z := component (root (Lottery.Bits k)).snd i
  let a := c.thenDo (bitPins k) (z.read (cellPins k))
  let off := (fixed false (Descriptor k)).both (Order.number 0 (k+1) _)
  refine ((Order.selectBy (cellPins k) r.fst.flag a off).same ?_).weaken (by omega)
  rintro ⟨sel,b,x,y,z⟩
  simp only [Nat.cast_zero]
  cases sel <;> cases b <;> fin_cases i <;> rfl

def yesCode (k : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => (tickets (decode z) i).isSome) (41000*(k+2)) := by
  let r := root (Lottery.Cell k)
  refine (((recordCode k i).thenDo (cellPins k) r.fst.flag).same ?_).weaken (by omega)
  intro x
  change (Lottery.put _).1 = _
  cases tickets (decode x) i <;> rfl

def degreeCode (k p : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => (size (tickets (decode z) i) : Word p)) (41000*(p+k+2)) := by
  let r := root (Lottery.Cell k)
  let c := r.snd.project (wordOrder (k+1)) (liftWidth (k+1) p)
  refine (((recordCode k i).thenDo (cellPins k) c).same ?_).weaken (by omega)
  intro x
  rw [size_val]
  rfl

def liveCode (k : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => live (decode z) i) 200 := by
  let r := root (Descriptor k)
  refine ((r.fst.flag.meet (r.snd.fst.flag.disj (fixed (decide (i = 0)) _))).same ?_).weaken
    (by omega)
  rintro ⟨sel,b,x,y,z⟩
  cases sel <;> cases b <;> fin_cases i <;> rfl

def selectedCode (k : ℕ) :
    Code (fun z : Descriptor k => (decode z).isSome) 6 := by
  refine (root (Descriptor k)).fst.flag.same ?_
  rintro ⟨b,z⟩
  cases b <;> rfl

def cubicCode (k : ℕ) :
    Code (fun z : Descriptor k =>
      match decode z with | some (.inr _) => true | _ => false) 51 := by
  let r := root (Descriptor k)
  refine (r.fst.flag.meet r.snd.fst.flag).same ?_
  rintro ⟨sel,b,z⟩
  cases sel <;> cases b <;> rfl

end Routing

end UnitaryQFT.Preprocessing.Wired
