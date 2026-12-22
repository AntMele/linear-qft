import UnitaryQFT.Replicate.Halve

/-! Merge the unpaired ranks with both children of every rank returned by the smaller call. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


def append (x : Rows m A) (y : Rows n A) : Rows (m+n) A :=
  (fun i => Sum.elim x.1 y.1 (finSumFinEquiv.symm i),
   fun i => Sum.elim x.2 y.2 (finSumFinEquiv.symm i))

def combine (x : Data m p A) (y : Data n p A) :=
  append (oddRows x) (append (duplicate false y) (duplicate true y))

theorem append_weight [AddCommMonoid T] (x : Rows m A) (y : Rows n A) (f : A → T) :
    weight (append x y) f = weight x f + weight y f := by
  unfold weight
  rw [←Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp only [append,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem duplicate_weight [AddCommMonoid T] (y : Data n p A) (b : Bool) (f : Word p × A → T) :
    weight (duplicate b y) f = weight y (fun z => f (twice z.1 b,z.2)) := rfl

theorem rank [AddCommMonoid T] (x : Data m p A) (f : Word p × A → T) (b : Bool) :
    ordered x (fun z => f (twice z.1 b,z.2)) =
    ∑ i, ∑ j ∈ range (amount x i), f (((2*j+b.toNat:ℕ):Word p),(x.2 i).2) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have h : j < 2^p := by
    have := mem_range.mp hj
    have hh := ZMod.val_lt (x.2 i).1
    unfold amount at this
    split at this <;> omega
  simp only [twice,ZMod.val_natCast,Nat.mod_eq_of_lt h]

theorem combine_copies (h : Copies (downs x) y) : Copies x (combine x y) := by
  intro T _ f
  rw [combine,append_weight,append_weight,duplicate_weight,duplicate_weight,h,h,rank,rank,
    ←add_assoc,weight,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [half_amount,split_sum (fun j => f ((j:Word p),(x.2 i).2)) (amount x i)]
  cases hi : x.1 i <;>
    simp [oddRows,downs,amount,hi,twice,bit,Nat.testBit_zero]

theorem combine_size (h : Copies (downs x) y) :
    (support (combine x y).1).card = total x := Copies.card (combine_copies h)

end Replicate

end UnitaryQFT.Preprocessing.Wired
