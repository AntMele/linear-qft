import UnitaryQFT.Select.Groups

/-! The long table serves only the marked requests. We move those addresses to a short list, read their digits, and send each answer back to the original request. -/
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


abbrev Long (m p : ℕ) := Word (2^p) × Records m p

def narrow (c : Machine) (k : ℕ) (z : Long m p) : Input (2^p) (c.size k) p :=
  (z.1,(c.shrink k z.2).2)

def single (b : Bool) : Word 1 := if b then 1 else 0

def reconstruct (c : Machine) (k : ℕ) (z : Long m p) (j : Fin m) :=
  bit (c.expand m k (z.2.1,single ∘ extract (narrow c k z)) j) 0

theorem marked_ok (c : Machine) (k : ℕ) (z : Long m p)
    (h : (support z.2.1).card ≤ k) {j : Fin m} (hj : z.2.1 j = true) :
    reconstruct c k z j = bit z.1 (z.2.2 j).val := by
  obtain ⟨e,he⟩ := c.works (b:=1) k z.2 h
  obtain ⟨ha,hb⟩ := he ⟨j,hj⟩
  have hh (t : Bool) : bit (single t) 0 = t := by cases t <;> rfl
  dsimp only at ha hb
  unfold reconstruct
  rw [hb,Function.comp_apply,hh]
  simp only [narrow,extract,ha]

def longOrder (m p : ℕ) : Pos (Long m p) ≃ Fin (2^p+(m+m*p)) :=
  joinOrder (wordOrder _) (Compact.order _ _)

def inputOrder (s m p : ℕ) : Pos (Input s m p) ≃ Fin (s+m*p) :=
  joinOrder (wordOrder _) (arr (wordOrder p) m)

def reduceCost (c : Machine) (m p k : ℕ) :=
  c.bill m k p + 7*(m+m*p)+ c.size k + c.size k*p + 6*(c.size k*p) + 6*2^p

def reduce (c : Machine) (m p k : ℕ) :
    Code (narrow (m:=m) (p:=p) c k) (reduceCost c m p k) := by
  let src := Code.read (r:=fun j => Sum.inr (Sum.inl j))
    (f:=@Prod.fst (Word (2^p)) (Records m p)) (fun _ _ => rfl) (wordOrder (2^p))
  let t := (c.forward m k p).pre (r:=fun j => Sum.inr (Sum.inr j))
    (u:=@Prod.snd (Word (2^p)) (Records m p)) (fun _ _ => rfl) (Compact.order _ _)
  let v := t.map (r:=fun j => Sum.inr (Sum.inr j))
    (h:=@Prod.snd (Marks (c.size k)) (Words (c.size k) p)) (fun _ _ => rfl)
    (Compact.order _ _) (arr (wordOrder p) (c.size k))
  exact (src.both v).weaken (by unfold reduceCost;omega)

def toSingles (n : ℕ) :
    Code (fun z : Marks n => single ∘ z) (6*(n*1)) := by
  refine Code.read (r:=fun j => Sum.inr (j.1,())) ?_ (arr (wordOrder 1) n)
  rintro z ⟨i,p⟩
  change Fin 1 at p
  rw [Subsingleton.elim p (0:Fin 1)]
  change bit (single (z i)) 0 = z i
  cases z i <;> rfl

def returnCost (c : Machine) (m p k : ℕ) :=
  c.bill m k 1 + reduceCost c m p k + factor c * 2^p +
    2^p+c.size k*p + 8*c.size k + 14*m

def longRead (c : Machine) (m p k : ℕ)
    (h : allowance c*(c.size k+1)*(p+2)^5 ≤ 2^p) :
    Code (reconstruct (m:=m) (p:=p) c k) (returnCost c m p k) := by
  let s := (reduce c m p k).thenDo (inputOrder _ _ _) (linear c _ p _ h)
  let t := s.thenDo (lineOrder (c.size k)) (toSingles (c.size k))
  let u := Code.read (r:=fun j => Sum.inr (Sum.inr (Sum.inl j)))
    (f:=fun z : Long m p => z.2.1) (fun _ _ => rfl) (lineOrder m)
  let e := joinOrder (lineOrder m) (arr (wordOrder 1) (c.size k))
  let y := (u.both t).thenDo e (c.reverse m k 1)
  exact (y.map (r:=fun j : Pos (Marks m) => Sum.inr (j.1,(0:Fin 1)))
    (h:=fun x : Words m 1 => fun j => bit (x j) 0) (fun _ _ => rfl)
    (arr (wordOrder 1) m) (lineOrder m)).weaken (by unfold returnCost;omega)

end Select

end UnitaryQFT.Preprocessing.Wired
