import UnitaryQFT.Routing.Fields

/-! Convert each descriptor into three requests. A request carries its rectangle, whether to take the conjugate, and the number of copies to produce. -/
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

abbrev Key (m s t : ℕ) := Boxes m s t × Rows m (s+t)
abbrev Task (m n p s t : ℕ) := Key m s t × Rolls n p s t
abbrev Run (m n p s t : ℕ) := Task m n p s t × Pad p

def keyPins (m s t : ℕ) := joinOrder (gridPins m s t) (rowsPins m (s+t))
def taskPins (m n p s t : ℕ) := joinOrder (keyPins m s t) (rollPins n p s t)
def runPins (m n p s t : ℕ) := joinOrder (taskPins m n p s t) (wordOrder (3*2^p))

def request (p : ℕ) (x : Key m s t) := Events.send p x.1 (form x.2)
def split (r : Request m) : Fin m × Fin 3 := finProdFinEquiv.symm r

def atCode (s t p : ℕ) (r : Request m) :
    Code (fun z : Key m s t => (request p z).2 r) (42000*(p+(s+t)+2)) := by
  let z := root (Key m s t)
  let a := (z.snd.idx (split r).1).project (header (s+t)) (degreeCode (s+t) p (split r).2)
  let w := (z.fst.idx (split r).1).read (gridCodec s t).pins
  let d := fixed (decide ((split r).2 = 2)) (Key m s t)
  exact (a.both (w.both d)).weaken (by omega)

def sendCode (m p s t : ℕ) :
    Code (request (m:=m) (s:=s) (t:=t) p) (1200000*(m*(p+(s+t)+2))) := by
  let e := joinOrder (wordOrder p) (codec s t).pins
  let a := Code.gather (Index.fin (m*3)) e
    (v:=fun i (z : Key m s t) => (request p z).2 i) (atCode s t p)
  let u := Code.vector (Index.fin (m*3)) (v:=fun _ (_ : Key m s t) => true)
    (fun _ => fixed true _)
  exact (u.both a).weaken (by simp only [Index.fin];ring_nf;omega)

def assign (c : Machine) (J p : ℕ) (x : Key m s t) := allocate c J p x.1 (form x.2)

variable {J : ℕ}

def assignCode (c : Machine) (hk : s+t < p) (hJ : 0 < J) (hm : m*3 ≤ J*Select.slots p) :
    Code (assign (m:=m) (s:=s) (t:=t) c J p)
    (1400000*(m*(p+(s+t)+2)) + Replicate.bound c J 1 * 2^p) := by
  let C := Replicate.generate (codec s t) c (show 0 < p by omega) hJ hm
    (D₀:=1) (by omega)
  exact ((sendCode m p s t).thenDo (jobPins (m*3) p s t) C).weaken
    (by ring_nf;omega)

def feedCode (n p s t : ℕ) :
    Code (feedback (n:=n) (p:=p) (s:=s) (t:=t)) (50000*(n*(s+t+2))) := by
  let r := root (Rolls n p s t)
  let enc := gridCodec s t
  let key (i : Fin n) := Code.read (r:=fun j => Sum.inr (i,Sum.inr (enc.pins.symm j)))
    (f:=fun z : Rolls n p s t => enc.enc (z i).2)
    (by intro z j; dsimp only; rw [enc.eq]; exact word_read _ _ j) (wordOrder (s+t))
  let a (i : Fin n) := (key i).thenDo (wordOrder (s+t)) (liftWidth (s+t) (s+t+1))
  let z (i : Fin n) := (a i).plus (Order.number 1 (s+t+1) _)
  let d (i : Fin n) := (a i).both ((z i).both
    ((fixed false _).both (r.idx i).fst.fst.flag))
  refine (Code.gather (Index.fin n) (rep (s+t)).pins
    (v:=fun i (a : Rolls n p s t) => feedback a i) (fun i => (d i).same ?_)).weaken ?_
  · intro x
    simp only [feedback,Drawing.single,Nat.cast_add,Nat.cast_one]
    rfl
  · simp only [Index.fin];ring_nf;omega

end Routing

end UnitaryQFT.Preprocessing.Wired
