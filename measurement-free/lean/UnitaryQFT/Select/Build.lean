import UnitaryQFT.Select.Packets

/-! Only the mark computation processes all addresses through a sort. The wider data registers go through the linear routing circuit before the second sort. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}


def indexPayload (m q w : ℕ) :
    Code (material (m:=m) (q:=q) (w:=w)) (6*(2^q*(q+w))) := by
  let r (i : Fin (2^q)) : Read (Source m q w) (Word q × Word w) :=
    Sum.elim (fun p => Sum.inl (i.val.testBit p.val)) (fun p => Sum.inr (Sum.inr (i,p)))
  have hr (i : Fin (2^q)) : Reads (r i) (fun z => (asWord i,z.2 i)) := by
    rintro z (p|p)
    · exact bit_cast i.val p.isLt
    · rfl
  refine Code.read (r:=fun j => Sum.elim Sum.inl (r j.1) (joinLines q w j.2)) ?_
    ((Index.fin (2^q)).bits (q+w))
  rintro z ⟨i,p⟩
  exact ((read_join q w).comp (hr i)) z p

def nameCode (q w : ℕ) (h : m+2^q ≤ 2^u) :
    Code (packets (m:=m) (w:=w) (q:=q)) (7*(m*q)+markCost u q+6*(2^q*(q+w))) :=
  ((markAll q u h).pre (r:=fun p => Sum.inr (Sum.inl p))
    (u:=@Prod.fst (Addresses m q) (Words (2^q) w)) (fun _ _ => rfl)
    ((Index.fin m).bits q)).both (indexPayload m q w)

def rowBudget (n q w : ℕ) := n*(300+20*(q+w))

def prepareRows (n q w : ℕ) :
    Code (rows (n:=n) q w) (rowBudget n q w) := by
  let c := vector (Index.fin n)
    (v:=fun i (x : Records n (q+w)) => !x.1 i)
    (fun i => (wire (A:=Records n (q+w)) (Sum.inl (i,()))).inv)
  let t := Code.read (r:=fun p => Sum.inr (Sum.inr p))
    (f:=@Prod.snd (Marks n) (Words n (q+w))) (fun _ _ => rfl) ((Index.fin n).bits (q+w))
  let r : Read (Records n (q+w)) (Rows n q (Word w)) := fun j =>
    Sum.elim (fun i => Sum.inr (Sum.inr (j.1,⟨i.val+w,by have := i.isLt;omega⟩)))
      (Sum.elim (fun _ => Sum.inr (Sum.inl (j.1,())))
        (fun i => Sum.inr (Sum.inr (j.1,⟨i.val,by have := i.isLt;omega⟩)))) j.2
  have hr : Reads r (fun x => fun i =>
      (upper q w (x.2 i),x.1 i,lower q w (x.2 i))) := by
    rintro x ⟨i,j|j|j⟩
    · change bit (window q w (x.2 i)) j.val = bit (x.2 i) (j.val+w)
      rw [window,bit_cast _ j.isLt,Nat.testBit_div_two_pow];rfl
    · rfl
    · change bit (lower q w (x.2 i)) j.val = bit (x.2 i) j.val
      rw [lower,bit_cast _ j.isLt];rfl
  refine ((c.both t).map hr (Compact.order n _) (arr (rowOrder (wordOrder w) q) n)).weaken ?_
  simp only [Index.fin,rowBudget];ring_nf;omega

def gatherCost (c : Machine) (m q w u : ℕ) :=
  markCost u q + c.bill (2^q) m (q+w) +
    400*(2^q+c.size m+m)*(q+w+1)

def collapseCode (c : Machine) (q w : ℕ) (h : m+2^q ≤ 2^u) :
    Code (collapse (m:=m) (q:=q) (w:=w) c) (gatherCost c m q w u) := by
  let p := (nameCode q w h).thenDo (Compact.order _ _) (c.forward (2^q) m (q+w))
  let r := p.thenDo (Compact.order _ _) (prepareRows _ q w)
  let t := Code.read (r:=fun j => Sum.inr (Sum.inl j))
    (f:=@Prod.fst (Addresses m q) (Words (2^q) w)) (fun _ _ => rfl) ((Index.fin m).bits q)
  refine (r.both t).weaken ?_
  simp only [Index.fin,gatherCost,rowBudget];ring_nf;omega

end Select

end UnitaryQFT.Preprocessing.Wired
