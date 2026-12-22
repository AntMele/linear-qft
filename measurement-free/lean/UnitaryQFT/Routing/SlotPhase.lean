import UnitaryQFT.Routing.Lookup
import UnitaryQFT.Routing.Front

/-! An occupied slot supplies either the short constant or one signed digit of the long correction. It contributes zero outside its rectangle. -/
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

abbrev Pixel (p s t : ℕ) := Bool × Job s t × Full p s t × Bool
def pixelPins (p s t : ℕ) :=
  joinOrder boolOrder (joinOrder (codec s t).pins (joinOrder (drawPins p s t) boolOrder))

noncomputable def digitAmp (v : Digits.Tags) (x : Bool) :=
  if x then Complex.I^Digits.exponent v else 0

def digitBlock (p s t : ℕ) :
    Block (fun z : Pixel p s t => digitAmp z.2.2.1.1.2.1 z.2.2.2) 900 := by
  let r := root (Pixel p s t)
  let x := r.snd.snd.fst.fst.snd.fst
  let a := (r.snd.snd.snd.flag.inv.both x.snd.flag).both x.fst.flag
  refine ((Block.flags _ a).same ?_).bound (by decide)
  rintro ⟨sel,u,⟨⟨v,⟨i,j⟩,w⟩,z⟩,f⟩
  apply Eq.trans _ (Series.flag_eq f (Digits.exponent (i,j)))
  cases i <;> cases j <;> rfl

noncomputable def effectAt (h b : ℕ) (z : Pixel p s t) :=
  if inside z.2.1.1 z.2.2.1.2 then
    if z.2.2.1.1.1 then digitAmp z.2.2.1.1.2.1 z.2.2.2 else base p (s+t) h b
  else 0

def effectBlock (q : Ready p (s+t) h b d) :
    Block (effectAt (p:=p) (s:=s) (t:=t) h b) (390000000000*p) := by
  let r := root (Pixel p s t)
  let u := r.snd.fst.fst.pair r.snd.snd.fst.snd
  let f := (gridCodec s t).pins
  let a := u.project (joinOrder f f) (canvas s t)
  let z := Block.choose (pixelPins p s t) r.snd.snd.fst.fst.fst.flag
    (digitBlock p s t) (baseBlock q _)
  exact (Routing.filter z a).bound (by have := q.grid;have := q.large;omega)

noncomputable def pixel (h b : ℕ) (z : Pixel p s t) :=
  if z.1 then (if z.2.1.2 then conj (effectAt h b z) else effectAt h b z) else 1

def pixelCost := 19000000000000000

def pixelBlock (q : Ready p (s+t) h b d) :
    Block (pixel (s:=s) (t:=t) (p:=p) h b) (pixelCost*p) := by
  let r := root (Pixel p s t)
  let e := pixelPins p s t
  let v := effectBlock q
  exact ((Block.choose e r.snd.fst.snd.flag v.star v).guard e r.fst.flag).bound
    (by have := q.large; unfold pixelCost;omega)

end Routing

end UnitaryQFT.Preprocessing.Wired
