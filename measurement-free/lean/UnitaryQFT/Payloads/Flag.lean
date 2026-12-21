import UnitaryQFT.Payloads.Action

/-! A copied rejection bit has zero overlap with the clean workspace. The sign bit contributes a phase of minus one when set. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

def discardSet : Circuit Bool := hide boolOrder (copy boolOrder (readsId Bool))
def negativeSet : Circuit Bool := view (nzSign 1) boolOrder.symm
def check : Circuit (Bool × Bool) :=
  seq (right negativeSet Bool) (left discardSet Bool)

theorem discard_has : Has discardSet (diagonal fun b => if b then (0:ℂ) else 1) := by
  convert ((reads_id Bool).copy boolOrder).hide boolOrder using 1
  ext i j
  simp only [submatrix_apply,move,Matrix.of_apply,id_eq]
  simp only [xorSubset_zero]
  simp only [zeros_bool]
  cases i <;> cases j <;> simp

theorem negative_has : Has negativeSet (diagonal sign) := by
  have hh := (nz_has 1).view (word boolOrder) boolOrder.symm
    (fun x i => word_read boolOrder x i)
  convert hh using 1
  ext i j
  have he (x : Bool) : word boolOrder x = 0 ↔ x = false := by
    rw [←word_zeros boolOrder,Equiv.apply_eq_iff_eq,zeros_bool]
  simp [diagonal_apply,he,sign]; cases i <;> simp

theorem check_has : Has check (diagonal fun z => if z.1 then (0:ℂ) else sign z.2) := by
  convert (negative_has.rightD Bool).seq (discard_has.leftD Bool) using 1
  rw [diagonal_mul_diagonal]
  congr 1
  funext z; split <;> simp_all

theorem check_size : Size check 513 :=
  ((compare_size 1 true true (fun _ => false)).view (B:=Bool) boolOrder.symm).right Bool |>.seq
    (((copy_size boolOrder (readsId Bool)).hide boolOrder).left Bool)

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {c : Circuit A} {f : A → ℂ} {n : ℕ}

def applyFlag (c : Circuit A) := seq (right c (Bool × Bool)) (left check A)

omit [Fintype A] [DecidableEq A] in
theorem applyFlag_size (hc : Size c n) : Size (applyFlag c) (n+513) :=
  (hc.right _).seq (check_size.left A)

theorem applyFlag_has (hc : Has c (diagonal f)) :
    Has (applyFlag c) (diagonal (act f)) := by
  convert (hc.rightD (Bool × Bool)).seq (check_has.leftD A) using 1
  rw [diagonal_mul_diagonal]
  congr 1
  funext z; simp [act,ite_mul]

end Payloads

end UnitaryQFT.Preprocessing.Wired
