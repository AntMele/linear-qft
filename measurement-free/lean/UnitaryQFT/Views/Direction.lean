import UnitaryQFT.Views.Bits

/-! The input indices run from the most significant end of the word. The output indices run from its least significant end. Both address maps use fixed wires and zero padding. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace ViewBits

open Probes Panels BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff

variable {N : ℕ}


def side (pre : Bool) (x : Word N) := if pre then reverseBit x else bit x
def segment (pre : Bool) (w j : ℕ) (x : Word N) :=
  trim w (fun i => side pre x (j+i))

def pins (pre : Bool) (w N j : ℕ) : Read (Word N) (Word w) := fun i =>
  if h : j+i.val < N then
    .inr (if pre then ⟨N-1-(j+i.val),by omega⟩ else ⟨j+i.val,h⟩)
  else .inl false

theorem reads (pre : Bool) (w j N : ℕ) :
    Reads (pins pre w N j) (segment pre (N:=N) w j) := by
  intro x i
  change Fin w at i
  change bit (segment pre w j x) i.val = _
  rw [segment,low_bit _ i.isLt]
  by_cases h : j+i.val < N
  · rw [pins,dif_pos h]
    cases pre
    · rfl
    · exact if_pos h
  · rw [pins,dif_neg h]
    cases pre
    · exact bit_high x (not_lt.mp h)
    · exact if_neg h

def orient (pre : Bool) (z : Views N) : Streams := (side pre z.1,side pre z.2.1,side pre z.2.2)

def slice (pre : Bool) (w j : ℕ) (s : Wires (Views N) (Word N)) :
    Code (fun z => segment pre w j (s.get z)) (6*w) := by
  let f : Read (Views N) (Word w) := fun i =>
    (pins pre w N j i).map id s.pins
  refine Code.read (r:=f) ?_ (wordOrder w)
  intro x i
  rw [reads pre w j N (s.get x) i]
  dsimp only [f]
  cases pins pre w N j i with
  | inl b => rfl
  | inr k => exact s.good x k

def portionCode (pre : Bool) (N j w : ℕ) :
    Code (fun z : Views N => pack w (offset j (orient pre z))) (18*w) := by
  let r := Wires.root (Views N)
  let f := slice (N:=N) pre w j
  exact ((f r.fst).both ((f r.snd.fst).both (f r.snd.snd))).weaken (by omega)

end ViewBits

end UnitaryQFT.Preprocessing.Wired
