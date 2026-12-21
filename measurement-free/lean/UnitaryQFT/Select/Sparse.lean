import UnitaryQFT.Select.Build

/-! Combining sparse movement with the second lookup gives all requested words in their original order. The proof holds for every address list, including repeated addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}


def secondCost (c : Machine) (m q w u v : ℕ) :=
  c.size m*(q+(1+w))+m*q+gatherCost c m q w u + Order.cost v q w

set_option maxHeartbeats 1500000 in
def requested (c : Machine) (q w : ℕ) (h : m+2^q ≤ 2^u) (hv : c.size m + m ≤ 2^v) :
    Code (readList (m:=m) (q:=q) (w:=w)) (secondCost c m q w u v) := by
  let e := joinOrder (arr (rowOrder (wordOrder w) q) (c.size m)) (arr (wordOrder q) m)
  let t := queryCode (wordOrder w) q hv
  exact ((collapseCode c q w h).thenDo e t).same (retrieve c hv)

end Select

end UnitaryQFT.Preprocessing.Wired
