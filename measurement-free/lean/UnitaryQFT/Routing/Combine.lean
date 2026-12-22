import UnitaryQFT.Routing.Bundle

/-! Average over the padding, the ordered samples and the row descriptors. The ordinary and exceptional branches then give half the truncated expansion. -/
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
variable {c : Machine} {J r : ℕ}

noncomputable def actOnKey (c : Machine) (J p h b d : ℕ) (u : Key m s t) :=
  Events.selected c J p h b d u.1 (form u.2)

def pickBlock (f : Fits c J m p s t) (q : Ready p (s+t) h b d) :
    Block (actOnKey (m:=m) (s:=s) (t:=t) c J p h b d)
      (work c J d m p (s+t) + 600000000*bulk m (Events.slots c J p) p (s+t)) := by
  let n := Events.slots c J p
  let r := root (Key m s t)
  let a := r.snd.project (rowsPins m (s+t)) (eligibleCode d f.grid f.rows)
  let u := ((runBlock f q).average (wordOrder _)).average (rollPins n p s t)
  exact (Routing.filter u a).bound (by dsimp only [n,bulk];ring_nf;omega)

def keyCode (m s t p : ℕ) :
    Code (fun z : Boxes m s t × Coins m (s+t) p => (z.1,raw z.2))
      (1600000*((m+1)*(p+(s+t)+2))) := by
  let r := root (Boxes m s t × Coins m (s+t) p)
  let a := r.fst.read (gridPins m s t)
  let u := r.snd.project (coinsPins m (s+t) p) (rawCode m (s+t) p)
  exact (a.both u).weaken (by ring_nf;omega)

set_option maxHeartbeats 600000 in
def branchBlock (f : Fits c J m p s t) (q : Ready p (s+t) h b d) :
    Block (branch (m:=m) (s:=s) (t:=t) c J p h b d)
      (work c J d m p (s+t) + 700000000*bulk m (Events.slots c J p) p (s+t)) := by
  let r := root (Boxes m s t × Coins m (s+t) p)
  let e := coinsPins m (s+t) p
  let a := r.snd.project e (validCode m (s+t) p)
  let v := (pickBlock f q).pull (keyPins m s t) (keyCode m s t p)
  exact ((Routing.filter v a).average e).bound (by unfold bulk;ring_nf;omega)

def midSize (c : Machine) (J d m p k : ℕ) := 76*((Drawing.fee d + 55)*(m*p) +
  (work c J d m p k + 700000000*bulk m (Events.slots c J p) p k)) + 950000

def halfway (f : Fits c J m p s t) (q : Ready p (s+t) h b d) (hd : d ≤ J) (hb : 2 ≤ b) :
    Block (fun z : Boxes m s t => clipped p (s+t) h b d (volumes z) / 2)
      (midSize c J d m p (s+t)) := by
  let a := Block.midpoint (gridPins m s t) (ordinaryBlock m q) (branchBlock f q)
  exact a.same fun x => congrArg (· / 2) (allocation c J p q f.grid hd hb f.rows x)

end Routing

end UnitaryQFT.Preprocessing.Wired
