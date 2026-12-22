import UnitaryQFT.Gather.Routes

/-! To return the replies, recompute the marks used to compact the rows. The number of rows halves at successive levels, so recomputing the forward circuit at each level preserves the linear bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable (r : Reducer B) (c : Machine) (l : Codec A a) (u : Codec B b)
  (join : Code (fun z : B × B => r.join z.1 z.2) g)


def signals (c : Machine) (m k p a b : ℕ) :=
  sideCost c m k p a + cost c p a k (c.size (2^k)) +
    100*(m+c.size (2^k)+c.size (2^(k+1)))*(p+a+b+1) +
    routeCost c (Width m (c.size (2^k))) (2^(k+1)) b

def splitAt (x : Bus m (c.size (2^(k+1))) p A B) :=
  let sub := compact c l (2^k) (downs x.1)
  let w := combine x.1 (produce c l p k sub)
  (x.1,answers c u (2^(k+1)) w x.2)

def splitCode (m k p : ℕ) :
    Code (splitAt (m:=m) (k:=k) (p:=p) c l u) (signals c m k p a b) := by
  let n := c.size (2^k)
  let s := c.size (2^(k+1))
  let sub := (midCode l c m k p).thenDo (pinOrder l n p) (produceCode l c p k n)
  let v := ((plainCode l m p).both sub).thenDo
    (joinOrder (pinOrder l m p) (pinOrder l n p)) (connect l m n p)
  let first := Code.read (r:=fun j => .inr (.inl j))
    (f:=@Prod.fst (Data m p A) (Fin s → B)) (fun _ _ => rfl) (pinOrder l m p)
  let second := Code.read (r:=fun j => .inr (.inr j))
    (f:=@Prod.snd (Data m p A) (Fin s → B)) (fun _ _ => rfl) (arr u s)
  let mask := first.thenDo (pinOrder l m p) (marksCode l v)
  let t := (mask.both second).thenDo (joinOrder (lineOrder (Width m n)) (arr u s))
    (answerCode c (Width m n) (2^(k+1)) u)
  exact (first.both t).weaken (by unfold signals sideCost;dsimp only [n,s,Width,pitch];ring_nf;omega)

def unpaired (x : Bus m (Width m n) p A B) :=
  trim r (oddRows x.1).1 (tail m n x.2)

def tailCode (m n p : ℕ) :
    Code (unpaired r (m:=m) (n:=n) (p:=p) (A:=A))
      (500000*m*(p+a+b+1)) := by
  let f := (marksCode l (oddCode l m p)).pre
    (r:=fun j => .inr (.inl j)) (u:=@Prod.fst (Data m p A) (Fin (Width m n) → B))
    (fun _ _ => rfl) (pinOrder l m p)
  let t := Code.read (r:=fun j => .inr (.inr (place (.inl j.1),j.2)))
    (f:=fun x : Bus m (Width m n) p A B => tail m n x.2)
    (fun _ _ => rfl) (arr u m)
  exact ((f.both t).thenDo (joinOrder (lineOrder m) (arr u m)) (trimCode r u m)).weaken
    (by unfold pitch steps;ring_nf;omega)

end Gather

end UnitaryQFT.Preprocessing.Wired
