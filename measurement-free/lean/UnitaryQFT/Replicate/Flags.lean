import UnitaryQFT.Replicate.Pins

/-! The unpaired record uses the low count bit. A count of at least two enables the recursive call. -/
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

variable (l : Codec A a) (c : Machine)


def atLeast (p : ℕ) (i : Fin m) :
    Code (fun x : Data m p A => x.1 i && decide (2 ≤ (x.2 i).1.val)) (35000*(p+1)) := by
  let a := (ltConst p 2).pre (col_read i p A) (wordOrder p)
  let b := wire (A:=Data m p A) (Sum.inl (i,()))
  exact ((b.meet a.inv).same (by
    intro x
    by_cases h : 2 ≤ (x.2 i).1.val
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mp h])).weaken (by omega)

def lowPin (p : ℕ) (i : Fin m) : Code (fun x : Data m p A => bit (x.2 i).1 0) 6 := by
  by_cases hp : 0 < p
  · exact Code.read (r:=fun _ => Sum.inr (Sum.inr (i,Sum.inl ⟨0,hp⟩)))
      (fun _ _ => rfl) boolOrder
  · exact (fixed false (Data m p A)).same fun x => (bit_high _ (not_lt.mp hp)).symm

def steps (m p a : ℕ) := 400000*m*(p+a+1)

include l in
def downCode (m p : ℕ) :
    Code (downs (A:=A) (m:=m) (p:=p)) (steps m p a) := by
  let u := vector (Index.fin m)
    (v:=fun i (x : Data m p A) => x.1 i && decide (2 ≤ (x.2 i).1.val)) (fun i => atLeast p i)
  exact (u.both (updatePins m (pairs_read p) l)).weaken
    (by simp only [Index.fin,steps];ring_nf;omega)

include l in
def oddCode (m p : ℕ) :
    Code (oddRows (A:=A) (m:=m) (p:=p)) (steps m p a) := by
  let u := vector (Index.fin m)
    (v:=fun i (x : Data m p A) => x.1 i && bit (x.2 i).1 0)
    (fun i => (wire (A:=Data m p A) (Sum.inl (i,()))).meet (lowPin p i))
  exact (u.both (updatePins m ((inc_read p false).comp (pairs_read p)) l)).weaken
    (by simp only [Index.fin,steps];ring_nf;omega)

include l in
def twiceCode (m p : ℕ) (b : Bool) :
    Code (duplicate (A:=A) (m:=m) (p:=p) b) (steps m p a) := by
  let u := Code.read (r:=fun j => .inr (.inl j)) (f:=@Prod.fst (Marks m) (Fin m → Word p × A))
    (fun _ _ => rfl) (lineOrder m)
  exact (u.both (updatePins m (inc_read p b) l)).weaken
    (by simp only [steps];ring_nf;omega)

end Replicate

end UnitaryQFT.Preprocessing.Wired
