import UnitaryQFT.Routing.Mixture

/-! Each row uses three replies. The third factor is conjugated before multiplying the row amplitudes. -/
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

abbrev Returned (m s t : ℕ) := Key m s t × Replies m (s+t)
def returnedPins (m s t : ℕ) := joinOrder (keyPins m s t) (reportPins (m*3) (s+t))

def linePrice (d : ℕ) := priceMix d + 3*turned d

def frontBlock (q : Ready p (s+t) h b d) :
    Block (fun z : Line s t => front (p:=p) h b d z.1 (decode z.2.1) z.2.2)
      (linePrice d*p) := by
  let c := Routing.product (f:=fun i (z : Line s t) =>
    Events.turn i (localHead (p:=p) h b d z.1 (decode z.2.1) i (z.2.2 i))) (headBlock q)
  exact ((mixBlock q).prod c).bound (by unfold linePrice;ring_nf;omega)

def lineAt (s t : ℕ) (i : Fin m) : Wires (Returned m s t) (Line s t) := by
  let r := root (Returned m s t)
  exact (r.fst.fst.idx i).pair ((r.fst.snd.idx i).pair
    (Wires.array (fun j => r.snd.idx (addr i j))))

def factorsBlock (m : ℕ) (q : Ready p (s+t) h b d) :
    Block (fun z : Returned m s t => factors (p:=p) h b d z.1.1 (form z.1.2) z.2)
      ((linePrice d + 2000)*(m*p)) := by
  let c := fun i : Fin m => (lineAt s t i).act (linePins s t) (frontBlock q)
  refine (Routing.product (f:=fun i (z : Returned m s t) =>
    front (p:=p) h b d (z.1.1 i) (form z.1.2 i) (fun j => z.2 (addr i j))) c).bound ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  have := q.grid
  have := q.large
  ring_nf
  omega

def ordinaryBlock (m : ℕ) (q : Ready p (s+t) h b d) :
    Block (quickBatch (m:=m) (s:=s) (t:=t) p h b d)
      ((Drawing.fee d + 55)*(m*p)) := by
  let r := root (Boxes m s t)
  let c := fun i : Fin m => (r.idx i).act (gridCodec s t).pins (localPhase q)
  refine (Routing.product (f:=fun i (z : Boxes m s t) =>
    quick p (s+t) h b d (Events.volume (z i))) c).bound ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  have := q.grid
  ring_nf
  omega

end Routing

end UnitaryQFT.Preprocessing.Wired
