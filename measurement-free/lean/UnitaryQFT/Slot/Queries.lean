import UnitaryQFT.Slot.Locations

/-! A request for a coefficient carries its degree. A request for the argument uses degree zero. Unused slots carry zeros in both address fields. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Query (K p : ℕ) := Pick K p × Slice K p

def ask (x : Query K p) (i : Fin K) : Cell p :=
  (decide (i.val ≤ x.1.1.val),
   if i.val ≤ x.1.1.val then x.1.2 i else 0,
   (x.2.2 i).1, if i.val < x.2.1.val then (x.2.2 i).2 else 0)

theorem load_bound (x : Query K p) :
    ∑ i, Digits.load (ask x i) ≤ required x.1 + positions x.2 := by
  rw [required,positions,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold Digits.load ask amountAt place
  split_ifs <;> simp
  omega

theorem asks (x : Query K p) (hk : x.1.1.val+1 ≤ K) (hn : x.2.1.val ≤ K)
    (i : Fin x.2.1.val) :
    ask x (i.castLE hn) = arg (front hk x.1.2) i.val (front hn x.2.2 i) := by
  have hh : i.val < x.2.1.val := i.isLt
  simp only [ask,arg,front,Reciprocal.index,Fin.coe_castLE,hh,if_true,Nat.lt_succ_iff]
  split <;> rfl

def pickWidth (K p : ℕ) := p+K*p
def pickOrder (K p : ℕ) : Pos (Pick K p) ≃ Fin (pickWidth K p) :=
  joinOrder (wordOrder _) (arr (wordOrder p) K)

def queryWidth (K p : ℕ) := pickWidth K p + sliceWidth K p
def queryOrder (K p : ℕ) : Pos (Query K p) ≃ Fin (queryWidth K p) :=
  joinOrder (pickOrder _ _) (sliceOrder _ _)

def topCode (p : ℕ) (i : Fin K) : Code
    (fun z : Pick K p => (decide (i.val ≤ z.1.val),if i.val ≤ z.1.val then z.2 i else 0))
    (73000*(p+1)) := by
  let a := head p i
  let g := selectBy (wordOrder p) a (get p i) (number 0 p (Pick K p))
  exact ((a.both g).same (by intro z;simp)).weaken (by omega)

def bottomCode (p : ℕ) (i : Fin K) : Code
    (fun z : Slice K p => ((z.2 i).1,if i.val < z.1.val then (z.2 i).2 else 0))
    (onCost p+2100*(p+1)) := by
  let a := active p i
  let tag := Code.read (f:=fun z : Slice K p => (z.2 i).1)
    (r:=fun j => .inr (.inr (i,.inl j))) (fun _ _ => rfl) bitsTwo
  let f := selectBy (wordOrder p) a (point p i) (number 0 p (Slice K p))
  exact ((tag.both f).same (by intro z; simp)).weaken (by omega)

end Slot

end UnitaryQFT.Preprocessing.Wired
