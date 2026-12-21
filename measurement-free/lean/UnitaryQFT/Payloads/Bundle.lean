import UnitaryQFT.Payloads.Signed
import UnitaryQFT.Payloads.Load

/-! After computing and undoing the random shifts, the exact clean block is the diagonal operator in the batch estimate. -/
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


variable (i : Index I) (j : Index J) (o : Index O) (q : Index K)
  {p : Plan (Source J O K a n k m s) ((Bool × Bool) × Payload J O K s)}
  {c : Circuit (Input I s × Payload J O K s)}

def bundle (p : Plan (Source J O K a n k m s) ((Bool × Bool) × Payload J O K s))
    (c : Circuit (Input I s × Payload J O K s)) : Circuit (Input I s) :=
  signed (Arguments.pairOrder i s) (outputOrder j o q s) (randomOrder j o q a n k m s) p c

def bundleCost (i j o h a n k m s g l : ℕ) :=
  signedCost (i*s+i*s) (j*s+o+h*s) (initialWidth a n k m+(o+(j*s+h*s))) g l

theorem bundle_size (hp : p.Cost b) (hc : Size c l) :
    Size (bundle i j o q p c) (bundleCost i.count j.count o.count q.count a n k m s b l) :=
  signed_size _ _ _ hp hc

set_option maxHeartbeats 1500000 in
theorem bundle_has {C P : Matrix O J ℤ} {rows : Finset J → Finset J}
    {change : Change J O} (h : PivotMean C P rows change) (G H : Matrix J I ℤ)
    (E : Matrix K J ℤ) (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) (hs : s ≤ 2^a)
    (hw : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (hp : p.Computes (emit e s t rows E change))
    (hc : Has c (diagonal fun z => sample G H C P E f z.2 z.1)) :
    Has (bundle i j o q p c) (batch t G H (randomMap C P) E rows f) := by
  have hh := signed_has (Arguments.pairOrder i s) (outputOrder j o q s)
    (randomOrder j o q a n k m s) hp hc
  have he : initialWidth a n k m + (o.count+(j.count*s+q.count*s)) =
      Sparse.budget a n k m + rawBits J O K s := by
    rw [rawBits,o.card,j.card,q.card]; unfold initialWidth Sparse.budget; ring
  convert hh using 1
  unfold batch
  congr 1
  funext x
  have hy := average e h G H E f hf hs hw x
  rw [batch,diagonal_apply_eq,←he] at hy
  exact hy.symm

end Payloads

end UnitaryQFT.Preprocessing.Wired
