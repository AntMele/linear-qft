import UnitaryQFT.Select.Linear

/-! For a dense group of 2^p lookups use one row per bit and one row per request. With these dimensions there is no need to compact the table. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


def denseInput (x : Input (2^p) (2^p) p) : Table (2^p) (2^p) p Bool :=
  (fun i => (asWord i,false,bit x.1 i.val),x.2)

theorem dense_all (x : Input (2^p) (2^p) p) :
    Encodes (denseInput x).1 (fun j => bit x.1 j.val) := by
  constructor
  · intro j _
    change bit x.1 j.val = bit x.1 (asWord j).val
    rw [asWord,ZMod.val_natCast_of_lt j.isLt]
  · intro j _
    exact ⟨asIndex j,rfl,word_index j⟩

def denseInputCode (p : ℕ) :
    Code (denseInput (p:=p)) (6*(2^p*(p+(1+1))+2^p*p)) := by
  let r : Read (Input (2^p) (2^p) p) (Table (2^p) (2^p) p Bool) :=
    Sum.elim (fun j => Sum.elim (fun i => Sum.inl (j.1.val.testBit i.val))
      (Sum.elim (fun _ => Sum.inl false) (fun _ => Sum.inr (Sum.inl j.1))) j.2)
      (fun z => Sum.inr (Sum.inr z))
  refine Code.read (r:=r) ?_
    (joinOrder (arr (rowOrder boolOrder p) (2^p)) (arr (wordOrder p) (2^p)))
  rintro z (⟨j,i|i|i⟩|⟨j,i⟩)
  · exact bit_cast j.val i.isLt
  · rfl
  · rfl
  · rfl

theorem denseSize (p : ℕ) :
    2^p*(p+(1+1))+2^p*p+6*(2^p*(p+(1+1))+2^p*p)+Order.cost (p+1) p 1 ≤
      9000000*2^p*(p+2)^3 := by
  unfold Order.cost;rw [pow_succ 2 p];ring_nf;omega

set_option maxHeartbeats 1500000 in
def dense (p : ℕ) :
    Code (extract (s:=2^p) (m:=2^p) (p:=p)) (9000000*2^p*(p+2)^3) := by
  let h : 2^p+2^p ≤ 2^(p+1) := by rw [pow_succ,mul_two]
  let e := joinOrder (arr (rowOrder boolOrder p) (2^p)) (arr (wordOrder p) (2^p))
  exact (((denseInputCode p).thenDo e (queryCode boolOrder p h)).same
    (v:=extract) (fun z => funext (query_ok boolOrder h (z:=denseInput z)
      (dense_all z)))).weaken (denseSize p)

end Select

end UnitaryQFT.Preprocessing.Wired
