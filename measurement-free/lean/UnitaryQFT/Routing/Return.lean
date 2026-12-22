import UnitaryQFT.Routing.Send

/-! The return circuit combines the replies from all the slots belonging to a given factor. -/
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
variable {J : ℕ}

def returnTo (c : Machine) (J p : ℕ) (z : Task m (Events.slots c J p) p s t) :=
  Events.gather c J p z.1.1 (form z.1.2) z.2

set_option maxHeartbeats 1300000 in
def backCode (c : Machine) (hk : s+t < p) (hJ : 0 < J) (hm : m*3 ≤ J*Select.slots p) :
    Code (returnTo (m:=m) (s:=s) (t:=t) c J p)
      (1500000*(m*(p+(s+t)+2)) + 60000*(Events.slots c J p*(p+(s+t)+2)) +
        Gather.factor c J 21000 * 2^p) := by
  let n := Events.slots c J p
  let r := root (Task m n p s t)
  let a := r.fst.project (keyPins m s t) (sendCode m p s t)
  let v := r.snd.project (rollPins n p s t) (feedCode n p s t)
  let g := Gather.generate (Drawing.reduce (s+t)) c (codec s t) (rep (s+t))
    (merge (s+t)) (show 0 < p by omega) hJ hm (D₀:=21000) (by omega)
  exact ((a.both v).thenDo (joinOrder (jobPins (m*3) p s t) (reportPins n (s+t))) g).weaken
    (by dsimp only [n]; ring_nf;omega)

end Routing

end UnitaryQFT.Preprocessing.Wired
