import UnitaryQFT.Gather.Collect

/-! Wire the two children of each rank to the same local gate list. Unmarked answers are replaced by the identity of the reduction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable (r : Reducer B) (c : Machine) (l : Codec A a) (u : Codec B b)
  (join : Code (fun z : B × B => r.join z.1 z.2) g)


@[inline] def arr (u : Codec B b) (m : ℕ) := arrOrder (Equiv.refl (Fin m)) u.pins

def keep (e : Pos B ≃ Fin b) (z : B) :
    Code (fun x : Bool × B => if x.1 then x.2 else z) (3000*b) := by
  let v (i : Fin b) (x : Bool × B) := if x.1 then atBit x.2 (e.symm i) else atBit z (e.symm i)
  let f := vector (Index.fin b) (v:=v) (fun i =>
    (wire (A:=Bool × B) (Sum.inl ())).choose (wire (A:=Bool × B) (Sum.inr (e.symm i)))
      (fixed (atBit z (e.symm i)) _))
  refine (f.thenDo (lineOrder b) (Code.read
    (r:=fun j => Sum.inr (e j,())) (f:=fun a => (word e).symm ((bitsEquiv b).symm a)) ?_ e)).same ?_ |>.weaken ?_
  · intro x j
    have hh := word_read e ((word e).symm ((bitsEquiv b).symm x)) (e j)
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply,←bitsEquiv_apply,
      Equiv.apply_symm_apply] at hh
    exact hh.symm
  · intro x
    apply (word e).injective
    rw [Equiv.apply_symm_apply]
    apply (bitsEquiv b).injective
    funext j
    rw [Equiv.apply_symm_apply,bitsEquiv_apply,word_read]
    cases hx : x.1 <;> simp [hx,v]
  · simp only [Index.fin]; omega

def trimCode (m : ℕ) :
    Code (fun x : Marks m × (Fin m → B) => trim r x.1 x.2)
      (40000*m*(b+1)) := by
  let f (i : Fin m) := (keep u.pins r.nil).pre
    (u:=fun x : Marks m × (Fin m → B) => (x.1 i,x.2 i))
    (r:=fun j => .inr (Sum.map (fun k => (i,k)) (fun k => (i,k)) j))
    (by rintro x (j|j) <;> rfl) (joinOrder boolOrder u.pins)
  exact (gather (Index.fin m) u.pins (v:=fun i (x : Marks m × (Fin m → B)) =>
    trim r x.1 x.2 i) f).weaken (by simp only [Index.fin]; ring_nf;omega)

include join in
def adjCode (m n : ℕ) :
    Code (adjacents r m n) (n*(9*(7*(b+b)+g)+7*b)) := by
  let f (i : Fin n) := join.pre (u:=fun x : Fin (Width m n) → B =>
      (x (place (.inr (.inl i))),x (place (.inr (.inr i)))))
    (r:=fun j => Sum.inr (Sum.elim (fun a => (place (.inr (.inl i)),a))
      (fun a => (place (.inr (.inr i)),a)) j))
    (by rintro x (j|j) <;> rfl) (joinOrder u.pins u.pins)
  exact gather (Index.fin n) u.pins (v:=fun i x => adjacents r m n x i) f

end Gather

end UnitaryQFT.Preprocessing.Wired
