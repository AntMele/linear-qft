import UnitaryQFT.Routing.Accept

/-! Prepare the two records used to compute a correction. The first carries the ordered replies to each row. The second keeps the occupied slots and the random bits for the budget check. -/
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

structure Fits (c : Machine) (J m p s t : ℕ) : Prop where
  positive : 0 < J
  grid : s+t < p
  rows : m ≤ 2^p
  count : m*3 ≤ J*Select.slots p
  capacity : Events.slots c J p ≤ 2^(2*p)
  table : Window c (Events.slots c J p) p (p+shift c J)

abbrev Inputs (m n p s t : ℕ) := Returned m s t × Invoice m n p s t
def inputPins (m n p s t : ℕ) :=
  joinOrder (returnedPins m s t) (invoicePins m n p s t)

def bundle (c : Machine) (J p : ℕ) (z : Run m (Events.slots c J p) p s t) :
    Inputs m (Events.slots c J p) p s t :=
  ((z.1.1,returnTo c J p z.1),(z.1.1.2,(assign c J p z.1.1,z.1.2),z.2))

def dispatch (c : Machine) (J : ℕ) :=
  Gather.factor c J 21000 + Replicate.bound c J 1

set_option maxHeartbeats 1000000 in
def bundleCode (f : Fits c J m p s t) :
    Code (bundle (m:=m) (s:=s) (t:=t) c J p)
      (3200000*bulk m (Events.slots c J p) p (s+t)+dispatch c J * 2^p) := by
  let n := Events.slots c J p
  let r := root (Run m n p s t)
  let a := r.fst.fst.read (keyPins m s t)
  let b := r.fst.project (taskPins m n p s t) (backCode c f.grid f.positive f.count)
  let u := r.fst.fst.snd.read (rowsPins m (s+t))
  let v := r.fst.fst.project (keyPins m s t) (assignCode c f.grid f.positive f.count)
  let z := r.fst.snd.read (rollPins n p s t)
  let w := u.both ((v.both z).both r.snd.word)
  exact ((a.both b).both w).weaken (by dsimp only [n,bulk,dispatch];ring_nf;omega)

def extras (c : Machine) (J : ℕ) :=
  9*dispatch c J + (10*readCharge c+6)*2^shift c J

def work (c : Machine) (J d m p k : ℕ) :=
  (linePrice d+2000)*(m*p) + registerCost*(Events.slots c J p*p) +
    160000000*bulk m (Events.slots c J p) p k + extras c J*2^p

noncomputable def run (c : Machine) (J p h b d : ℕ) (z : Run m (Events.slots c J p) p s t) :=
  attempt c J p h b d z.1.1.1 (form z.1.1.2) z.1.2 z.2

set_option maxHeartbeats 1200000 in
def runBlock (f : Fits c J m p s t) (q : Ready p (s+t) h b d) :
    Block (run (m:=m) (s:=s) (t:=t) c J p h b d) (work c J d m p (s+t)) := by
  let n := Events.slots c J p
  let a := factorsBlock m q
  let b₀ := contributionBlock f.table q f.grid f.rows f.capacity
  let e := inputPins m n p s t
  let u := ((Block.onFirst a (Invoice m n p s t)).prod
    (Block.onSecond b₀ (Returned m s t))).pull e (bundleCode f)
  refine (u.same ?_).bound ?_
  · intro z
    simp only [bundle,run,attempt,contribution,payable,returnTo,assign,mul_ite,mul_zero]
  · unfold work contributionSize bulk extras readSize
    rw [pow_add]
    dsimp only [n]
    ring_nf
    omega

end Routing

end UnitaryQFT.Preprocessing.Wired
