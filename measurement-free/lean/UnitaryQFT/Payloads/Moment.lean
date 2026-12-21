import UnitaryQFT.Payloads.Action
import UnitaryQFT.Encoding.ExpandCircuit

/-! Averaging the implemented controls and arguments over independent bits gives the signed batch, including the factor three quarters. -/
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

variable (e : Cell J J K ↪ Fin n × Fin k)


abbrev Source (J O K : Type) (a n k m s : ℕ) := Raw a n k m × RawShift J O K s

noncomputable def emit (s t : ℕ) (rows : Finset J → Finset J)
    (E : Matrix K J ℤ) (change : Change J O) (u : Source J O K a n k m s) :=
  result e E change (selector e s t rows u.1,u.2)

theorem shift_avg (E : Matrix K J ℤ) (change : Change J O)
    (F : Payload J O K s → ℂ) (x : Selection a n k) :
    (∑ z : RawShift J O K s, act F (result e E change (x,z))) /
        (2:ℂ)^rawBits J O K s =
      value (fun y => (∑ w, evalSign F (payload E change s y w)) /
        (2:ℂ)^rawBits J O K s) (assignedTerm e x) := by
  rw [← (splitRawShift J O K s).sum_comp (fun z => act F (result e E change (x,z)))]
  simp_rw [evaluate]
  cases assignedTerm e x <;> simp [value]

set_option maxHeartbeats 1300000 in
omit [DecidableEq I] in
theorem average {C P : Matrix O J ℤ} {rows : Finset J → Finset J} {change : Change J O}
    (hp : PivotMean C P rows change) (G H : Matrix J I ℤ) (E : Matrix K J ℤ)
    (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) (hs : s ≤ 2^a)
    (hw : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (x : Input I s) :
    (∑ u : Source J O K a n k m s, act (fun y => sample G H C P E f y x)
      (emit e s t rows E change u)) /
      (2:ℂ)^(Sparse.budget a n k m + rawBits J O K s) =
      batch t G H (randomMap C P) E rows f x x := by
  let F := fun y => sample G H C P E f y x
  rw [Fintype.sum_prod_type,pow_add,mul_comm (2^Sparse.budget a n k m : ℂ),
    ← div_div,Finset.sum_div]
  simp only [emit]
  simp_rw [shift_avg]
  rw [selector_batch hp G H E e f hf hs hw x]
  field_simp

end Payloads

end UnitaryQFT.Preprocessing.Wired
