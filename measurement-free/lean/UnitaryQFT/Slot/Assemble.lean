import UnitaryQFT.Slot.Queries

/-! We form each half of the addresses across the whole array before joining the two halves. This avoids copying the full input into each slot. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Halves (K p : ℕ) := (Fin K → Bool × Word p) × (Fin K → Digit p)

def reunite (z : Halves K p) (i : Fin K) := ((z.1 i).1,(z.1 i).2,z.2 i)

def rearrange (K p : ℕ) : Read (Halves K p) (Requests K p) := fun j =>
  match j.2 with
  | .inl a => .inr (.inl (j.1,.inl a))
  | .inr (.inl a) => .inr (.inl (j.1,.inr a))
  | .inr (.inr a) => .inr (.inr (j.1,a))

theorem rearranged (K p : ℕ) : Reads (rearrange K p) reunite := by
  rintro _ ⟨i,a|a|a⟩ <;> rfl

def halfCost (K p : ℕ) := 7*pickWidth K p + K*(9*(73000*(p+1))+7*(1+p)) +
  (7*sliceWidth K p + K*(9*(onCost p+2100*(p+1))+7*digitWidth p))

def askCost (K p : ℕ) := K*(1+p)+K*digitWidth p + halfCost K p + 6*(K*(1+(p+(2+p))))

def askCode (K p : ℕ) : Code (ask (K:=K) (p:=p)) (askCost K p) := by
  let e := joinOrder boolOrder (wordOrder p)
  let a := gather (Index.fin K) e
    (v:=fun i (z : Pick K p) => (decide (i.val ≤ z.1.val),if i.val ≤ z.1.val then z.2 i else 0))
    (topCode p)
  let b := gather (Index.fin K) (digitOrder p)
    (v:=fun i (z : Slice K p) => ((z.2 i).1,if i.val < z.1.val then (z.2 i).2 else 0))
    (bottomCode p)
  let u := a.pre (u:=@Prod.fst (Pick K p) (Slice K p)) (r:=fun j => .inr (.inl j))
    (fun _ _ => rfl) (pickOrder K p)
  let v := b.pre (u:=@Prod.snd (Pick K p) (Slice K p)) (r:=fun j => .inr (.inr j))
    (fun _ _ => rfl) (sliceOrder K p)
  exact (u.both v).map (rearranged K p) (joinOrder (arr e K) (arr (digitOrder p) K))
    (arr (cellOrder p) K)

end Slot

end UnitaryQFT.Preprocessing.Wired
