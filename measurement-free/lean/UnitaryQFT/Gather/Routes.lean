import UnitaryQFT.Gather.Local

/-! The output permutation is determined by the marked bits alone. Reading the same bits lets the circuit send a vector of replies back to the marked inputs. -/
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


abbrev Bus (m n p : ℕ) (A B : Type) := Data m p A × (Fin n → B)

def busPins (l : Codec A a) (u : Codec B b) (m n p : ℕ) :=
  joinOrder (pinOrder l m p) (arr u n)

include join in
def joinCode (m : ℕ) :
    Code (fun x : (Fin m → B) × (Fin m → B) => fun i => r.join (x.1 i) (x.2 i))
      (m*(9*(7*(b+b)+g)+7*b)) := by
  let f (i : Fin m) := join.pre
    (((reads_item i B).comp (reads_left _ (Fin m → B))).both
      ((reads_item i B).comp (reads_right _ _))) (joinOrder u.pins u.pins)
  exact gather (Index.fin m) u.pins
    (v:=fun i (x : (Fin m → B) × (Fin m → B)) => r.join (x.1 i) (x.2 i)) f

def backCost (c : Machine) (m n b : ℕ) :=
  routeCost c m n b + 50000*m*(b+1)

def backCode (m n : ℕ) :
    Code (fun x : Marks m × (Fin (c.size n) → B) =>
      trim r x.1 (answers (A:=Unit) c u n (x.1,fun _ => ()) x.2))
      (backCost c m n b) := by
  let g := Code.read (reads_left (Marks m) (Fin (c.size n) → B)) (lineOrder m)
  exact ((g.both (answerCode c m n u)).thenDo (joinOrder (lineOrder m) (arr u m))
    (trimCode r u m)).weaken (by unfold backCost;ring_nf;omega)

def marksCode {f : D → Data m p A} (v : Code f g) :
    Code (fun x => (f x).1) (pitch m p a+g+6*m) :=
  v.map (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (pinOrder l m p) (lineOrder m)

def leafCost (c : Machine) (m p a b : ℕ) :=
  1000000*(m+c.size 1)*(p+a+b+1) + routeCost c m 1 b

def baseCode (m p : ℕ) :
    Code (fun x : Bus m (c.size (2^0)) p A B => collect r c l u p 0 x.1 x.2)
      (leafCost c m p a b) := by
  let f := (marksCode l (oddCode l m p)).pre
    (r:=fun j => .inr (.inl j)) (u:=@Prod.fst (Data m p A) (Fin (c.size 1) → B)) (fun _ _ => rfl) (pinOrder l m p)
  let t := Code.read (r:=fun j => .inr (.inr j)) (f:=@Prod.snd (Data m p A) (Fin (c.size 1) → B)) (fun _ _ => rfl) (arr u (c.size 1))
  have hh := ((f.both t).thenDo (joinOrder (lineOrder m) (arr u (c.size 1)))
    (backCode r c u m 1))
  exact hh.weaken (by unfold leafCost backCost pitch steps;ring_nf;omega)

end Gather

end UnitaryQFT.Preprocessing.Wired
