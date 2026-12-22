import UnitaryQFT.Replicate.Marked

/-! The packing and unpacking steps are fixed wire permutations. The compacting circuit routes exactly the marked rows. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable {c : Machine} {l : Codec A a} {z : Data m p A}


def storeCode (m : ℕ) (e : Codec A a) :
    Code (store (m:=m) e) (6*(m+m*a)) := by
  apply read (r:=fun j => Sum.inr (Sum.map id (Prod.map id e.pins.symm) j)) _ (Compact.order m a)
  rintro x (i|⟨j,k⟩)
  · rfl
  · simpa only [Equiv.apply_symm_apply] using (e.bits (x.2 j) (e.pins.symm k))

def fetchCode (m : ℕ) (e : Codec A a) :
    Code (fetch (m:=m) e) (6*(m+m*a)) := by
  apply read (r:=fun j => Sum.inr (Sum.map id (Prod.map id e.pins) j)) _ (layout m e.pins)
  rintro x (i|⟨j,k⟩)
  · rfl
  · exact e.unpack _ _

def routeCost (c : Machine) (m n a : ℕ) :=
  c.bill m n a + 7*(m+m*a) + 7*(c.size n + c.size n*a)

@[inline] def compressCode (c : Machine) (m n : ℕ) (e : Codec A a) :
    Code (compress (m:=m) c e n) (routeCost c m n a) :=
  (((storeCode m e).thenDo (Compact.order m a) (c.forward m n a)).thenDo
    (Compact.order (c.size n) a) (fetchCode _ e)).weaken (by unfold routeCost;omega)

@[inline] def answerCode (c : Machine) (m n : ℕ) (l : Codec B b) :
    Code (fun x : Marks m × (Fin (c.size n) → B) =>
      answers (A:=Unit) c l n (x.1,fun _ => ()) x.2)
      (routeCost c m n b) := by
  let f : Code (fun x : Marks m × (Fin (c.size n) → B) =>
      (x.1,fun j => l.enc (x.2 j))) (6*(m+c.size n*b)) := by
    apply read (r:=fun j => Sum.inr (Sum.map id (Prod.map id l.pins.symm) j)) _
      (joinOrder (lineOrder m) (arrOrder (Equiv.refl _) (wordOrder b)))
    rintro x (i|⟨j,k⟩)
    · rfl
    · simpa only [Equiv.apply_symm_apply] using (l.bits (x.2 j) (l.pins.symm k))
  let g : Code (fun x : Words m b => fun j => l.dec (x j)) (6*(m*b)) := by
    apply read (r:=fun j => Sum.inr (Prod.map id l.pins j)) _ (arrOrder (Equiv.refl _) l.pins)
    rintro x ⟨j,k⟩
    exact l.unpack _ _
  exact ((f.thenDo (joinOrder (lineOrder m) (arrOrder (Equiv.refl _) (wordOrder b)))
    (c.reverse m n b)).thenDo ((Index.fin m).bits b) g).weaken
      (by simp only [Index.fin,routeCost];omega)

end Replicate

end UnitaryQFT.Preprocessing.Wired
