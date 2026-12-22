import UnitaryQFT.Replicate.Merge

/-! Changing the rank requires only fixed bit projections. The controls decide which of the rows are active. -/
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


def incPins (p : ℕ) (b : Bool) : Read (Word p) (Word p) :=
  fun i => if i.val = 0 then .inl b else .inr ⟨i.val-1,by omega⟩

theorem inc_read (p : ℕ) (b : Bool) : Reads (incPins p b) (fun u => twice u b) := by
  intro u j
  change Fin p at j
  change bit (twice u b) j.val = _
  rw [twice,bit_cast _ j.isLt,show 2*u.val+b.toNat = Nat.bit b u.val by cases b <;> simp [Nat.bit]]
  rcases j with ⟨_|j,h⟩
  · rw [Nat.testBit_bit_zero];rfl
  · rw [Nat.testBit_bit_succ];rfl

theorem pairs_read (p : ℕ) : Reads (Select.windowWires p p 1) (pairs (p:=p)) :=
  Select.window_reads p p 1

@[inline] def col (i : Fin m) (p : ℕ) (A : Type) [Reg A] :
    Read (Data m p A) (Word p) := fun j => .inr (.inr (i,.inl j))

theorem col_read (i : Fin m) (p : ℕ) (A : Type) [Reg A] :
    Reads (col i p A) (fun x => (x.2 i).1) := fun _ _ => rfl

@[inline] def updatePins {r : Read (Word p) (Word p)} {f : Word p → Word p}
    (m : ℕ) (hr : Reads r f) (l : Codec A a) :
    Code (fun x : Data m p A => fun i => (f (x.2 i).1,(x.2 i).2)) (6*(m*(p+a))) :=
  read (r:=fun j => match j.2 with
    | .inl k => Sum.map id (fun t => Sum.inr (j.1,Sum.inl t)) (r k)
    | .inr k => .inr (.inr (j.1,.inr k)))
    (by
      rintro x ⟨i,j|j⟩
      · change atBit (f _) j = _
        rw [hr]
        change Sum.elim _ _ (r j) =
          Sum.elim _ _ (Sum.map id (fun t => Sum.inr (i,Sum.inl t)) (r j))
        cases r j <;> rfl
      · rfl)
    (arrOrder (Equiv.refl _) (joinOrder (wordOrder p) l.pins))

end Replicate

end UnitaryQFT.Preprocessing.Wired
