import UnitaryQFT.Select.Marked

/-! All requests consult the short table. Only marked slots need the long table, and we select its replies in those slots. The validity condition is used only in the proof of the answers. -/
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


abbrev Tables (m p d : ℕ) := Long m p × Input (2^d) m d

def combine (x : Marks m × Marks m × Marks m) (i : Fin m) :=
  if x.1 i then x.2.1 i else x.2.2 i

def hybrid (c : Machine) (k : ℕ) (z : Tables m p d) : Marks m :=
  combine (z.1.2.1,reconstruct c k z.1,extract z.2)

theorem hybrid_ok (c : Machine) (k : ℕ) (z : Tables m p d)
    (h : (support z.1.2.1).card ≤ k) (i : Fin m) :
    hybrid c k z i = if z.1.2.1 i then bit z.1.1 (z.1.2.2 i).val else extract z.2 i := by
  unfold hybrid combine
  dsimp only
  split
  next hi => exact marked_ok c k _ h hi
  next => rfl

def mergeCode (m : ℕ) : Code (combine (m:=m)) (m*(9*221+7)) := by
  let c (i : Fin m) := wire (A:=Marks m × Marks m × Marks m) (Sum.inl (i,()))
  let a (i : Fin m) := wire (A:=Marks m × Marks m × Marks m) (Sum.inr (Sum.inl (i,())))
  let b (i : Fin m) := wire (A:=Marks m × Marks m × Marks m) (Sum.inr (Sum.inr (i,())))
  exact vector (Index.fin m) (v:=fun i z => combine z i) (fun i => (c i).choose (a i) (b i))

def hybridCost (c : Machine) (m p d k : ℕ) :=
  2010*m + 7*(2^p+(m+m*p)) + returnCost c m p k +
    7*(2^d+m*d) + batchCost m d

def hybridCode (c : Machine) (m p d k : ℕ)
    (h : allowance c*(c.size k+1)*(p+2)^5 ≤ 2^p) :
    Code (hybrid (m:=m) (p:=p) (d:=d) c k) (hybridCost c m p d k) := by
  let f := (longRead c m p k h).pre (r:=fun j => Sum.inr (Sum.inl j))
    (u:=@Prod.fst (Long m p) (Input (2^d) m d)) (fun _ _ => rfl) (longOrder m p)
  let t := (denseMany m d).pre (r:=fun j => Sum.inr (Sum.inr j))
    (u:=@Prod.snd (Long m p) (Input (2^d) m d)) (fun _ _ => rfl) (inputOrder _ _ _)
  let l := Code.read (r:=fun j => Sum.inr (Sum.inl (Sum.inr (Sum.inl j))))
    (f:=fun z : Tables m p d => z.1.2.1) (fun _ _ => rfl) (lineOrder m)
  let e := joinOrder (lineOrder m) (joinOrder (lineOrder m) (lineOrder m))
  exact ((l.both (f.both t)).thenDo e (mergeCode m)).weaken (by unfold hybridCost;omega)

end Select

end UnitaryQFT.Preprocessing.Wired
