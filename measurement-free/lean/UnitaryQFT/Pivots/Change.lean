import UnitaryQFT.Pivots.Repair

/-! The same selected positions determine the row pattern and the conditional sample of the skew matrix. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}

namespace Route

variable (p : Route O J d)

abbrev Request (J O : Type) := (J → Bool) × (J → Bool) × (O → Bool)

def requestOrder (j : Index J) (o : Index O) :
    Pos (Request J O) ≃ Fin (j.count+(j.count+o.count)) :=
  joinOrder (Code.flags j) (joinOrder (Code.flags j) (Code.flags o))

def give (v : (J → Bool) → O → Bool) (C : Matrix O J ℤ) (x : Request J O) :=
  p.change v C (activeSet x.1) (activeSet x.2.1) x.2.2

theorem give_eq (v : (J → Bool) → O → Bool) (C : Matrix O J ℤ) (x : Request J O) :
    p.repair (p.inputs v C x) = p.give v C x := by
  simpa only [give,bits_activeSet] using p.repair_eq v C (activeSet x.1) (activeSet x.2.1) x.2.2

def makeChange (j : Index J) (o : Index O) {C : Matrix O J ℤ}
    {c t : Net J O} (hc : c.Prints C a) (ht : t.Prints (repeatRows p.send) b)
    {v : (J → Bool) → O → Bool} (hv : Code v l) :
    Code (p.give v C) (l+2100*j.count+322000*o.count*(d+1)+532*(a+b)) := by
  let y := hv.thenDo (Code.flags o) (p.chosen o)
  let m := y.pre (reads_left (J → Bool) ((J → Bool) × (O → Bool))) (Code.flags j)
  let r : Read (Request J O) ((J → Bool) × (O → Bool)) :=
    Sum.elim (fun i => .inr (.inl i)) (fun k => .inr (.inr (.inr k)))
  have hr : Reads r (fun x => (x.1,x.2.2)) := by rintro x (i|i) <;> rfl
  let e := joinOrder (Code.flags j) (Code.flags o)
  let z := (signalCode j o hc ht).pre hr e
  let w := Code.read (reads_right (J → Bool) ((J → Bool) × (O → Bool))) e
  let u := ((m.both z).both w).thenDo (updateOrder j o) (p.repairCode o)
  refine (u.same (p.give_eq _ _)).weaken ?_
  ring_nf; omega

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
