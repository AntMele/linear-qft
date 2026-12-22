import UnitaryQFT.Drawing.List
import UnitaryQFT.Order.Pick

/-! The two endpoints and the two flags fit in 2k+4 bits. Three comparisons and two selections implement the reduction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def bitCodec : Codec Bool 1 where
  pins := boolOrder
  enc b := (b.toNat:Word 1)
  dec v := bit v 0
  left := by decide
  bits := by rintro (_|_) ⟨⟩ <;> decide

def rep (k : ℕ) : Codec (Report k) (k+1+(k+1+(1+1))) :=
  (Codec.plain _).prod ((Codec.plain _).prod (bitCodec.prod bitCodec))

def merge (k : ℕ) :
    Code (fun z : Report k × Report k => (reduce k).join z.1 z.2)
      (20000*(k+1)) := by
  let a := Code.read (r:=fun j => .inr (Sum.inl (Sum.inl j)))
    (f:=fun z : Report k × Report k => z.1.1) (fun _ _ => rfl) (wordOrder _)
  let b := Code.read (r:=fun j => .inr (Sum.inr (Sum.inl j)))
    (f:=fun z : Report k × Report k => z.2.1) (fun _ _ => rfl) (wordOrder _)
  let x := Code.read (r:=fun j => .inr (Sum.inl (Sum.inr (Sum.inl j))))
    (f:=fun z : Report k × Report k => z.1.2.1) (fun _ _ => rfl) (wordOrder _)
  let y := Code.read (r:=fun j => .inr (Sum.inr (Sum.inr (Sum.inl j))))
    (f:=fun z : Report k × Report k => z.2.2.1) (fun _ _ => rfl) (wordOrder _)
  let first := Order.selectBy (wordOrder _) (Order.earlier a b) a b
  let last := Order.selectBy (wordOrder _) (Order.earlier x y) y x
  let bad := ((Code.read (r:=fun _ => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))
     (f:=fun z : Report k × Report k => z.1.2.2.1) (fun _ _ => rfl) boolOrder).disj
    (Code.read (r:=fun _ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
     (f:=fun z : Report k × Report k => z.2.2.2.1) (fun _ _ => rfl) boolOrder)).disj (Order.earlier b x)
  let long := (Code.read (r:=fun _ => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))
     (f:=fun z : Report k × Report k => z.1.2.2.2) (fun _ _ => rfl) boolOrder).disj
    (Code.read (r:=fun _ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
     (f:=fun z : Report k × Report k => z.2.2.2.2) (fun _ _ => rfl) boolOrder)
  exact (first.both (last.both (bad.both long))).weaken (by omega)

end Drawing

end UnitaryQFT.Preprocessing.Wired
