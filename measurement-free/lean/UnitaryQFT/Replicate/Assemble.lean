import UnitaryQFT.Replicate.Flags
import UnitaryQFT.Replicate.Produce

/-! Connect the odd rows to the two copies of each returned row. Their rank bits are the old rank shifted left and the choice of child. -/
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



abbrev Pins (m : ℕ) (X : Type) := (Fin m × Unit) ⊕ (Fin m × X)

def joinPins (m n : ℕ) (X : Type) :
    Pins (m+n) X → Bool ⊕ (Pins m X ⊕ Pins n X) := fun j =>
  match j with
  | .inl (i,b) => .inr (Sum.elim (fun t => .inl (.inl (t,b)))
      (fun t => .inr (.inl (t,b))) (finSumFinEquiv.symm i))
  | .inr (i,b) => .inr (Sum.elim (fun t => .inl (.inr (t,b)))
      (fun t => .inr (.inr (t,b))) (finSumFinEquiv.symm i))

abbrev appendPins (m n : ℕ) (A : Type) [Reg A] :
    Read (Rows m A × Rows n A) (Rows (m+n) A) := joinPins m n (Pos A)

omit [Fintype A] [DecidableEq A] in
theorem append_read (m n : ℕ) (A : Type) [Reg A] :
    Reads (appendPins m n A) (fun x => append x.1 x.2) := by
  rintro x (⟨i,b⟩|⟨i,b⟩)
  · obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    change atBit (Sum.elim _ _ _) b = _
    cases j <;> simp only [appendPins,joinPins,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> rfl
  · obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    change atBit (Sum.elim _ _ _) b = _
    cases j <;> simp only [appendPins,joinPins,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> rfl

@[inline] def pinOrder (m p : ℕ) := layout m (joinOrder (wordOrder p) l.pins)
def pitch (m p a : ℕ) := m+m*(p+a)

def reveal (n p : ℕ) :
    Code (fun u : Data n p A => append (duplicate false u) (duplicate true u))
      (1000000*n*(p+a+1)) := by
  let pair := ((twiceCode l n p false).both (twiceCode l n p true)).map
    (r:=joinPins n n (Fin p ⊕ Pos A))
    (append_read n n _) (joinOrder (pinOrder l n p) (pinOrder l n p)) (pinOrder l (n+n) p)
  exact pair.weaken (by unfold steps;ring_nf;omega)

def mergeStep (m n p : ℕ) : Code (fun u : Data m p A × Data n p A => append u.1 u.2)
    (6*(m+n+(m+n)*(p+a))) :=
  Code.read (r:=joinPins m n (Fin p ⊕ Pos A)) (append_read m n _) (pinOrder l (m+n) p)

def connect (m n p : ℕ) :
    Code (fun u : Data m p A × Data n p A => combine u.1 u.2)
      (2000000*(m+n)*(p+a+1)) := by
  let first := (oddCode l m p).pre (r:=fun j => .inr (.inl j))
    (u:=@Prod.fst (Data m p A) (Data n p A)) (fun _ _ => rfl) (pinOrder l m p)
  let pair := reveal l n p
  let second := pair.pre (r:=fun j => .inr (.inr j))
    (u:=@Prod.snd (Data m p A) (Data n p A)) (fun _ _ => rfl) (pinOrder l n p)
  exact ((first.both second).thenDo (joinOrder (pinOrder l m p) (pinOrder l (n+n) p))
    (mergeStep l m (n+n) p)).weaken (by unfold steps;ring_nf;omega)

end Replicate

end UnitaryQFT.Preprocessing.Wired
