import UnitaryQFT.Routing.Read

/-! Every active row has a canonical representation. The inactive rows ignore all their random descriptor bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Descriptor (k : ℕ) := Bool × Lottery.Bits k
abbrev Rows (m k : ℕ) := Fin m → Descriptor k

def cellPins (k : ℕ) := joinOrder boolOrder (wordOrder (k+1))
def triPins {B : Type} [Reg B] (e : Pos B ≃ Fin b) : Pos (Tr B) ≃ Fin (b+(b+b)) :=
  joinOrder e (joinOrder e e)
def bitPins (k : ℕ) := joinOrder boolOrder (triPins (cellPins k))
def header (k : ℕ) := joinOrder boolOrder (bitPins k)
def array {B : Type} [Reg B] (m : ℕ) (e : Pos B ≃ Fin b) : Pos (Fin m → B) ≃ Fin (m*b) :=
  arrOrder (Equiv.refl _) e

def rowsPins (m k : ℕ) := array m (header k)
def gapPins (m w : ℕ) := joinOrder (wordOrder w) (array m (wordOrder w))
def coinsPins (m k p : ℕ) := joinOrder (gapPins m (p+1)) (array m (bitPins k))
def gridPins (m s t : ℕ) := array m (gridCodec s t).pins
def tagPins := joinOrder boolOrder boolOrder
def digitPins (p : ℕ) := joinOrder tagPins (wordOrder p)
def pickPins (p : ℕ) := joinOrder boolOrder (digitPins p)
def drawPins (p s t : ℕ) := joinOrder (pickPins p) (gridCodec s t).pins
def rollPins (n p s t : ℕ) := array n (drawPins p s t)
def jobPins (n p s t : ℕ) := Replicate.layout n (joinOrder (wordOrder p) (codec s t).pins)
def reportPins (n k : ℕ) := array n (rep k).pins

def decode (z : Descriptor k) := Lottery.read z.1 z.2
def form (z : Rows m k) : Form m k := fun i => decode (z i)
def raw (z : Coins m k p) : Rows m k := fun i => ((Gaps.run z.1).2 i,z.2 i)

@[simp] theorem form_raw (z : Coins m k p) : form (raw z) = label z := rfl

open Wires

def rawCode (m k p : ℕ) : Code (raw (m:=m) (k:=k) (p:=p))
    (1400000*((m+1)*(p+k+2))) := by
  let r := root (Coins m k p)
  let c := r.fst.project (gapPins m (p+1)) (Gaps.code m (p+1))
  let v := c.both (r.snd.read (array m (bitPins k)))
  let e := joinOrder (joinOrder (wordOrder (p+1)) (Code.flags (Index.fin m))) (array m (bitPins k))
  let a := root (Gaps.Result m (p+1) × Draws m k)
  let d := Wires.array fun i : Fin m => (a.fst.snd.idx i).pair (a.snd.idx i)
  exact (v.thenDo e (d.read (rowsPins m k))).weaken (by simp only [Index.fin];ring_nf;omega)

def packCode (k : ℕ) :
    Code (fun z : Lottery.Cell k => Lottery.put (Lottery.get z)) (3000*(k+2)) := by
  let r := root (Lottery.Cell k)
  let f := Order.selectBy (wordOrder (k+1)) r.fst.flag r.snd.word (Order.number 0 (k+1) _)
  refine ((r.fst.flag.both f).same ?_).weaken (by omega)
  rintro ⟨b,z⟩
  change (b,if b then z else (↑(0:ℕ) : Degree k)) = _
  cases b <;> simp [Lottery.get,Lottery.put]

@[inline] def component {B : Type} [Reg B] {A : Type} [Reg A]
    (x : Wires A (Tr B)) (i : Fin 3) : Wires A B :=
  if i = 0 then x.fst else if i = 1 then x.snd.fst else x.snd.snd

def canonCode (k : ℕ) :
    Code (fun z : Lottery.Bits k => Lottery.encode (Lottery.decode z)) (30000*(k+2)) := by
  let r := root (Lottery.Bits k)
  let t (i : Fin 3) := (component r.snd i).project (cellPins k) (packCode k)
  let yes := (t 0).both ((t 1).both (t 2))
  let off := (fixed false (Lottery.Bits k)).both (Order.number 0 (k+1) _)
  let no := ((fixed true _).both r.snd.fst.snd.word).both (off.both off)
  let u := Order.selectBy (triPins (cellPins k)) r.fst.flag yes no
  refine ((r.fst.flag.both u).same ?_).weaken (by omega)
  rintro ⟨b,x,y,z⟩
  simp only [Nat.cast_zero]
  cases b <;> rfl

end Routing

end UnitaryQFT.Preprocessing.Wired
