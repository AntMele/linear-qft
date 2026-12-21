import UnitaryQFT.Slot.Degrees

/-! Count the digit positions and the quarter turns over the used part of the array. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Slice (K p : ℕ) := Count p × Positions K p
def digitWidth (p : ℕ) := 2+p
def digitOrder (p : ℕ) : Pos (Digit p) ≃ Fin (digitWidth p) :=
  joinOrder bitsTwo (wordOrder p)

def sliceWidth (K p : ℕ) := width p + K*digitWidth p
def sliceOrder (K p : ℕ) : Pos (Slice K p) ≃ Fin (sliceWidth K p) :=
  joinOrder (wordOrder _) (arr (digitOrder p) K)

def place (x : Slice K p) (i : Fin K) :=
  if i.val < x.1.val then (x.2 i).2.val+1 else 0
def turn (x : Slice K p) (i : Fin K) :=
  if i.val < x.1.val then exponent (x.2 i).1 else 0

def positions (x : Slice K p) := ∑ i, place x i
def phase (x : Slice K p) := ∑ i, turn x i

theorem positions_eq (z : Slice K p) (h : z.1.val ≤ K) :
    positions z = places (front h z.2) :=
  active_sum h (fun i => (z.2 i).2.val+1)

theorem phase_eq (z : Slice K p) (h : z.1.val ≤ K) :
    phase z = turns (front h z.2) :=
  active_sum h (fun i => exponent (z.2 i).1)

theorem positions_fit (hK : K ≤ 2^p) (z : Slice K p) : positions z < 2^width p :=
  fits hK (place z) (fun i => by have := ZMod.val_lt (z.2 i).2;unfold place;split <;> omega)

def onCost (p : ℕ) := 7*width p + 34000*(width p+1)+20
def active (p : ℕ) (i : Fin K) :
    Code (fun z : Slice K p => decide (i.val < z.1.val)) (onCost p) := by
  let c := (leConst (width p) i.val).pre (u:=@Prod.fst (Count p) (Positions K p))
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (wordOrder (width p))
  exact c.inv.same (by intro z;exact Bool.eq_iff_iff.mpr (by simp))

def point (p : ℕ) (i : Fin K) : Code (fun z : Slice K p => (z.2 i).2) (6*p) :=
  Code.read (r:=fun j => .inr (.inr (i,Sum.inr j))) (fun _ _ => rfl) (wordOrder p)

def locCost (p : ℕ) := onCost p + 6*p + p + 2400*width p + 3

def placeCode (p : ℕ) (i : Fin K) :
    Code (fun z : Slice K p => (↑(place z i):Count p)) (locCost p) :=
  (chooseWord (active p i) (point p i) (width p) 1).same (by intro z;simp [place])

def locations (K p : ℕ) : Code (fun z : Slice K p => (↑(positions z):Count p))
    (cost K (locCost p) (width p)) :=
  (tally (f:=fun i (z : Slice K p) => (↑(place z i):Count p)) (placeCode p)).same
    (fun z => tally_eq (place z))

end Slot

end UnitaryQFT.Preprocessing.Wired
