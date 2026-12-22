import UnitaryQFT.Replicate.Assemble

/-! Generate every stage of replication, including the two compactions and the original rows retained during recursion. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable (l : Codec A a) (c : Machine)


def partialCost (m k p a : ℕ) :=
  pitch m p a + steps m p a + routeCost c m (2^k) (p+a)

def sideCost (m k p a : ℕ) :=
  let n := c.size (2^k)
  pitch (m+(n+n)) p a + (pitch m p a + pitch n p a) +
    6*pitch m p a + pitch n p a + partialCost c m k p a +
    2000000*(m+n)*(p+a+1) + routeCost c (m+(n+n)) (2^(k+1)) (p+a)

def cost (p a : ℕ) : ℕ → ℕ → ℕ
  | 0,m => partialCost c m 0 p a
  | k+1,m => sideCost c m k p a + cost p a k (c.size (2^k))

def plainCode (m p : ℕ) : Code (id : Data m p A → Data m p A) (6*pitch m p a) :=
  Code.read (r:=Sum.inr) (fun _ _ => rfl) (pinOrder l m p)

def midCode (m k p : ℕ) :
    Code (fun u : Data m p A => compact c l (2^k) (downs u)) (partialCost c m k p a) :=
  (downCode l m p).thenDo (pinOrder l m p)
    (compressCode c m (2^k) ((Codec.plain p).prod l))

def produceCode (p : ℕ) : (k m : ℕ) →
    Code (produce (m:=m) c l p k) (cost c p a k m)
  | 0,m => (oddCode l m p).thenDo (pinOrder l m p)
      (compressCode c m 1 ((Codec.plain p).prod l))
  | k+1,m => by
    let n := c.size (2^k)
    let sub := (midCode l c m k p).thenDo (pinOrder l n p) (produceCode p k n)
    let v := ((plainCode l m p).both sub).thenDo
      (joinOrder (pinOrder l m p) (pinOrder l n p)) (connect l m n p)
    let h := v.thenDo (pinOrder l (m+(n+n)) p)
      (compressCode c (m+(n+n)) (2^(k+1)) ((Codec.plain p).prod l))
    exact h.weaken (by rw [cost];unfold sideCost;dsimp only [n,pitch]; omega)

end Replicate

end UnitaryQFT.Preprocessing.Wired
