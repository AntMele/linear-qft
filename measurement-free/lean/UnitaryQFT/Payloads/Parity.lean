import UnitaryQFT.Pivots.Binary
import UnitaryQFT.Encoding.ControlSign

/-! A single bit records the parity of all sign contributions. The subtraction in the batch formula flips this bit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}


def negParity (x : K → Bool) := !(bit (Code.wt x : Word 1) 0)

def parityCode (q : Index K) : Code (negParity (K:=K)) (134*q.count+34) :=
  (((Code.count q 1).thenDo (wordOrder 1) (Code.top 1 0)).inv).weaken (by omega)

omit [DecidableEq K] in
theorem parity_spec (x : K → Bool) :
    sign (negParity x) = -(∏ i, sign (x i)) := by
  have he : (∏ i, sign (x i)) = (-1 : ℂ)^Code.wt x := by
    simp [sign,Code.wt,prod_ite]
  rw [he,negParity,bit,Nat.testBit_zero,ZMod.val_natCast]
  change sign (!decide (Code.wt x % 2 % 2 = 1)) = _
  rw [Nat.mod_mod]
  have hp : (-1:ℂ)^Code.wt x = (-1:ℂ)^(Code.wt x % 2) := by
    have hu := Nat.mod_add_div (Code.wt x) 2
    calc
      _ = (-1:ℂ)^(Code.wt x % 2+2*(Code.wt x / 2)) := by rw [hu]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [hp]
  rcases Nat.mod_two_eq_zero_or_one (Code.wt x) with h|h <;> simp [h,sign]

def entries (q : Index K) : Code (entryBits (K:=K)) (q.count*(9*208+7)) := by
  refine Code.vector q (v:=fun i x => entryBits x i) ?_
  intro i
  let a := Code.wire (A:=Fields K K) (Sum.inl (i,()))
  let b := Code.wire (A:=Fields K K) (Sum.inr (.inl (i,())))
  let c := (Code.wire (A:=Fields K K) (Sum.inr (.inr (.inl (i,()))))).inv
  let d := Code.wire (A:=Fields K K) (Sum.inr (.inr (.inr (i,()))))
  exact ((b.meet c).xor (a.meet (c.meet d))).weaken (by omega)

def negateEntries (q : Index K) :
    Code (fun x : Fields K K => negParity (entryBits x)) (2014*q.count+34) :=
  ((entries q).thenDo (Code.flags q) (parityCode q)).weaken (by omega)

end Payloads

end UnitaryQFT.Preprocessing.Wired
