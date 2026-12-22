import UnitaryQFT.Pivots.Route
import UnitaryQFT.Encoding.PivotSample

/-! For a prescribed set of rows, toggle the bit of the first active preimage of each row. This is an involution for fixed inputs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}

namespace Route

variable (p : Route O J d)

open scoped symmDiff

def invert (x : O → Bool) (T : Finset J) (w : O → Bool) (o : O) :=
  if p.first x o && decide (p.send o ∈ T) then !w o else w o

def interchange (x : O → Bool) (T : Finset J) : (O → Bool) ≃ (O → Bool) where
  toFun := p.invert x T
  invFun := p.invert x T
  left_inv := by intro w; ext o; simp only [invert]; split <;> simp
  right_inv := by intro w; ext o; simp only [invert]; split <;> simp

omit [Fintype O] [Fintype J] in
theorem insert_apply (x : O → Bool) (T : Finset J) (o : O) (ho : p.first x o = true)
    (ht : p.send o ∉ T) (w : O → Bool) :
    p.interchange x (insert (p.send o) T) w = flip o (p.interchange x T w) := by
  funext v
  by_cases hv : v = o
  · subst v
    simp [interchange,invert,Encoding.flip,ho,ht]
  · have hh : p.first x v = true → p.send v ≠ p.send o :=
      fun h g => hv (p.one x h ho g)
    cases h : p.first x v
    · simp [interchange,invert,Encoding.flip,h,hv]
    · simp [interchange,invert,Encoding.flip,h,hv,hh h]

omit [Fintype J] in
theorem interchanges (x : O → Bool) (f : (O → Bool) → Finset J)
    (hv : ∀ o, p.first x o = true → ∀ w, f (flip o w) = {p.send o} ∆ f w)
    (T : Finset J) (ht : T ⊆ (activeSet x).image p.send) (w : O → Bool) :
    f (p.interchange x T w) = T ∆ f w := by
  induction T using Finset.induction_on with
  | empty =>
    have : p.interchange x ∅ w = w := by funext o; simp [interchange,invert]
    rw [this]; ext j; simp [mem_symmDiff]
  | @insert j T hj ih =>
    obtain ⟨o,he,ho⟩ := p.exists_first (ht (mem_insert_self j T))
    subst j
    rw [p.insert_apply x T o ho hj,hv o ho,ih (Subset.trans (subset_insert _ _) ht)]
    have he : insert (p.send o) T = ({p.send o} : Finset J) ∆ T := by
      ext k
      by_cases h : k = p.send o <;> simp [h,mem_symmDiff,hj]
    rw [he,symmDiff_assoc]

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
