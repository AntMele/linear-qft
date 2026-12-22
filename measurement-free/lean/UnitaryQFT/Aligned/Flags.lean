import UnitaryQFT.Aligned.Groups

/-! The rank decides whether all slots of a record are occupied. On the final record a slot is occupied exactly when its number is below the remainder. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


open Routing Order
variable [Reg A] [Fintype A] [DecidableEq A]

def quotient (p d : ℕ) :
    Code (fun x : Word p => (↑(x.val/2^d):Word p)) (6*p) :=
  Code.read (Select.window_reads p p d) (wordOrder p)

def copiesCode (p d : ℕ) : Code (copiesOf (p:=p) d) (400*(p+1)) := by
  let a := (quotient p d).plus (number 1 p (Word p))
  exact (a.same (by intro;simp [copiesOf])).weaken (by omega)

def liveCode (p : ℕ) (j : Fin (2^d)) :
    Code (fun z : Line p A => live z j) (50000*(p+d+1)) := by
  let z := Wires.root (Line p A)
  let v := z.snd.snd.fst
  let hi := v.project (wordOrder p) (quotient p d)
  let lo := v.project (wordOrder p) (liftWidth p d)
  let full := (z.snd.fst.word.both hi).thenDo (joinOrder (wordOrder p) (wordOrder p)) (before p)
  let part := (lo.thenDo (wordOrder d) (leConst d j.val)).inv
  refine ((z.fst.flag.meet (full.disj part)).same ?_).weaken (by omega)
  intro x
  have hh := (Nat.div_le_self (x.2.2.1.val) (2^d)).trans_lt (ZMod.val_lt x.2.2.1)
  simp only [live,v,z,Wires.root,Wires.fst,Wires.snd,id_eq,ZMod.val_natCast,Nat.mod_eq_of_lt hh]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

def batchPins (l : Codec A a) (m p : ℕ) := joinOrder (arr (wordOrder p) m) (arr l.pins m)
def linePins (l : Codec A a) (p : ℕ) := joinOrder boolOrder
  (joinOrder (wordOrder p) (joinOrder (wordOrder p) l.pins))

def groupCode (l : Codec A a) (m p d : ℕ) :
    Code (groups (A:=A) (m:=m) (p:=p) d) (5000*m*(p+a+1)) := by
  let z := Wires.root (BatchRows m p A)
  let f := fun i : Fin m => (z.fst.idx i).project (wordOrder p) (copiesCode p d)
  let u := fun i : Fin m => (f i).both (((z.fst.idx i).pair (z.snd.idx i)).read
    (joinOrder (wordOrder p) l.pins))
  let v := BitPlans.Code.gather (Index.fin _) (joinOrder (wordOrder p)
    (joinOrder (wordOrder p) l.pins)) u
  let t := Code.read (r:=fun _ => Sum.inl true) (f:=fun _ : BatchRows m p A => fun _ : Fin m =>
    true) (fun _ _ => rfl) (lineOrder m)
  exact (t.both v).weaken (by simp only [Index.fin];ring_nf;omega)

end Aligned

end UnitaryQFT.Preprocessing.Wired
