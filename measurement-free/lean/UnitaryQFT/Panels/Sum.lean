import UnitaryQFT.Panels.Rows

/-! The sum of the distances is independent of the window contents. Each term is selected by the same live flag used by the two phase tests. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Panels

open Probes BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff


def amount (x : Sheet n d p A) := ∑ i, debit (controls x i)
def count (x : Sheet n d p A) := ∑ i, active (controls x i)
noncomputable def test (pre : Bool) (x : Sheet n d p (Views w)) :=
  ∏ i, (Window.localPart p).test pre (streams (view x i)) (controls x i)

theorem charge_le (x : Sheet n d p A) : amount x ≤ count x * 2^p := by
  rw [count,sum_mul]
  exact sum_le_sum fun i _ => debitBound _

theorem charge_min {x : Sheet n d p (Views w)} (hx : test true x ≠ 0) :
    128*p*count x ≤ amount x := by
  rw [count,mul_sum]
  exact sum_le_sum fun i hi => (Window.localPart p).min_pair (prod_ne_zero_iff.mp hx i hi)

theorem norm_test (pre : Bool) (x : Sheet n d p (Views w)) : ‖test pre x‖ ≤ 1 := by
  rw [test,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => (Window.localPart p).norm_test _ _ _)

def rowCost (d p : ℕ) :=
  2^d+2^d*(p+(p+(1+1)))+500000*2^d*(p+d+1)+1100000*(2^d+1)*(p+1)
def amountCost (n d p : ℕ) := Slot.cost n (rowCost d p) (counter p)

variable [Reg A] [Fintype A] [DecidableEq A]
def amountCode (n d p : ℕ) :
    Code (fun x : Sheet n d p A => (↑(amount x): Word (counter p))) (amountCost n d p) := by
  let v (i : Fin n) := (controlCode (A:=A) p d i).thenDo (ctrlPins _ _) (debitCode _ _)
  exact (Slot.tally (f:=fun i (x : Sheet n d p A) => (↑(debit (controls x i)) : Word (counter p)))
    v).same (fun x => Slot.tally_eq _)

theorem amount_le (hp : 2 ≤ p) (hd : d ≤ p) (hn : n*2^d*p ≤ r*2^p) :
    amountCost n d p ≤ 70000000*(r+1)*2^p := by
  have ha := Nat.mul_le_mul_left (n*2^d) hd
  have hb : n*p ≤ n*2^d*p := Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right _ (by positivity))
  have hd' : n*2^d ≤ n*2^d*p := Nat.le_mul_of_pos_right _ (by omega)
  have he : n ≤ n*p := Nat.le_mul_of_pos_right _ (by omega)
  have hh : p+1 ≤ 2^p := Nat.lt_two_pow_self
  unfold amountCost Slot.cost counter Slot.width rowCost
  ring_nf at ha hn hb hd' he ⊢
  omega

end Panels

end UnitaryQFT.Preprocessing.Wired
