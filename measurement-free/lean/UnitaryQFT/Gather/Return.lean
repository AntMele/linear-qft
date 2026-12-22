import UnitaryQFT.Gather.Split

/-! Each level makes just one recursive call on paired data. The odd reply goes straight to the last join at that level. -/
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


def inside (c : Machine) (m k p a b g : ℕ) :=
  partialCost c m k p a + routeCost c m (2^k) b +
    2000000*(m+c.size (2^k))*(p+a+b+g+1)

def smaller (x : Bus m (Width m (c.size (2^k))) p A B) :=
  let sub := compact c l (2^k) (downs x.1)
  let t := adjacents r m (c.size (2^k)) x.2
  returnTo r c u (k:=k) (downs x.1) (collect r c l u p k sub) t

include join in
def insideCode (m k p : ℕ)
    (ih : Code (fun x : Bus (c.size (2^k)) (c.size (2^k)) p A B =>
      collect r c l u p k x.1 x.2) d) :
    Code (smaller r c l u (m:=m) (k:=k) (p:=p)) (inside c m k p a b g + d) := by
  let n := c.size (2^k)
  let first := Code.read (r:=fun j => .inr (.inl j))
    (f:=@Prod.fst (Data m p A) (Fin (Width m n) → B)) (fun _ _ => rfl) (pinOrder l m p)
  let marks := first.thenDo (pinOrder l m p) (marksCode l (downCode l m p))
  let sub := first.thenDo (pinOrder l m p) (midCode l c m k p)
  let pairs := (adjCode r u join m n).pre (r:=fun j => .inr (.inr j))
    (u:=@Prod.snd (Data m p A) (Fin (Width m n) → B)) (fun _ _ => rfl) (arr u _)
  let out := (sub.both pairs).thenDo (busPins l u n n p) ih
  exact ((marks.both out).thenDo (joinOrder (lineOrder m) (arr u n))
    (backCode r c u m (2^k))).weaken (by
      unfold inside backCost steps
      dsimp only [n,pitch,Width];ring_nf;omega)

def cost (c : Machine) (p a b g : ℕ) : ℕ → ℕ → ℕ
  | 0,m => leafCost c m p a b
  | k+1,m =>
    signals c m k p a b + inside c m k p a b g +
      1000000*(m+c.size (2^k))*(p+a+b+g+1) +
        cost c p a b g k (c.size (2^k))

include join in
def collectCode (p : ℕ) : (k m : ℕ) →
    Code (fun x : Bus m (c.size (2^k)) p A B => collect r c l u p k x.1 x.2)
      (cost c p a b g k m)
  | 0,m => baseCode r c l u m p
  | k+1,m => by
    let n := c.size (2^k)
    let v := insideCode r c l u join m k p (collectCode p k n)
    let finish := (v.both (tailCode r l u m n p)).thenDo
      (joinOrder (arr u m) (arr u m)) (joinCode r u join m)
    have hh := (splitCode c l u m k p).thenDo (busPins l u m (Width m n) p) finish
    exact hh.weaken (by rw [cost];dsimp only [n,Width,pitch];ring_nf;omega)

end Gather

end UnitaryQFT.Preprocessing.Wired
