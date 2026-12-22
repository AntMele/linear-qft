import UnitaryQFT.Replicate.Counts

/-! Pair successive ranks and reserve the last rank when the number of copies is odd. -/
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


def pairs (v : Word p) : Word p := ↑(v.val/2)
def twice (j : Word p) (b : Bool) : Word p := ↑(2*j.val + b.toNat)

def downs (x : Data m p A) : Data m p A :=
  (fun i => x.1 i && decide (2 ≤ (x.2 i).1.val), fun i => (pairs (x.2 i).1,(x.2 i).2))

def oddRows (x : Data m p A) : Data m p A :=
  (fun i => x.1 i && bit (x.2 i).1 0, fun i => (twice (pairs (x.2 i).1) false,(x.2 i).2))

def duplicate (b : Bool) (x : Data m p A) : Data m p A :=
  (x.1,fun i => (twice (x.2 i).1 b,(x.2 i).2))

@[simp] theorem pairs_val (v : Word p) : (pairs v).val = v.val/2 := by
  rw [pairs,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt v))]

theorem half_amount (x : Data m p A) (i : Fin m) : amount (downs x) i = amount x i/2 := by
  cases h : x.1 i <;> simp [amount,downs,h]
  omega

theorem down_le (x : Data m p A) : 2*total (downs x) ≤ total x := by
  rw [total,mul_sum]
  exact sum_le_sum fun i _ => by rw [half_amount];omega

theorem count_le (x : Data m p A) : (support (downs x).1).card ≤ total (downs x) := by
  rw [←weight_card]
  refine sum_le_sum fun i _ => ?_
  rw [half_amount]
  cases h : x.1 i <;> simp [downs,h,amount]
  split <;> omega

theorem split_sum [AddCommMonoid T] (f : ℕ → T) (n : ℕ) :
    (∑ j ∈ range n, f j) = (if n % 2 = 1 then f (2*(n/2)) else 0) +
      (∑ j ∈ range (n/2), f (2*j)) + ∑ j ∈ range (n/2), f (2*j+1) := by
  have hh (t : ℕ) : (∑ j ∈ range (2*t), f j) =
      (∑ j ∈ range t, f (2*j)) + ∑ j ∈ range t, f (2*j+1) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ];abel
  split
  · conv_lhs => arg 1; arg 1; rw [show n = 2*(n/2)+1 by omega]
    rw [sum_range_succ,hh]
    abel
  · rw [zero_add,←hh,show 2*(n/2)=n by omega]

end Replicate

end UnitaryQFT.Preprocessing.Wired
