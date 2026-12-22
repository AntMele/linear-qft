import UnitaryQFT.Replicate.Generate

/-! Read the replies to each request in rank order. Pairing adjacent ranks before reducing them preserves their order, even when the operation does not commute. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


structure Reducer (B : Type) where
  nil : B
  join : B → B → B
  left : ∀ a, join nil a = a
  right : ∀ a, join a nil = a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)

namespace Reducer
variable (r : Reducer B)

def scan (f : ℕ → B) : ℕ → B
  | 0 => r.nil
  | n+1 => r.join (scan f n) (f n)

theorem congr {f g : ℕ → B} (h : ∀ i < n, f i = g i) :
    r.scan f n = r.scan g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,ih (fun i hi => h i (by omega)),h n (by omega)]

def group2 (f : ℕ → B) (i : ℕ) := r.join (f (2*i)) (f (2*i+1))

theorem pairs (f : ℕ → B) (n : ℕ) :
    r.scan f (2*n) = r.scan (r.group2 f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,scan,scan,ih,r.assoc,scan]
    rfl

theorem halve (f : ℕ → B) (n : ℕ) :
    r.scan f n = r.join (r.scan (r.group2 f) (n/2))
      (if n % 2 = 1 then f (2*(n/2)) else r.nil) := by
  rw [←r.pairs]
  split
  · have hh : n = 2*(n/2)+1 := by omega
    exact (congrArg (r.scan f) hh).trans (by rw [scan])
  · rw [r.right];congr 1;omega

end Reducer

structure Maps (x : Data m p A) (y : Data n p A)
    (tag : Fin m → ℕ → Fin n) : Prop where
  live : ∀ i j, j < amount x i → y.1 (tag i j) = true
  read : ∀ i j, j < amount x i → y.2 (tag i j) = ((j:Word p),(x.2 i).2)
  distinct : ∀ i j i' j', j < amount x i → j' < amount x i' →
    tag i j = tag i' j' → i = i' ∧ j = j'

def Tracks (r : Reducer B) (x : Data m p A) (y : Data n p A)
    (back : (Fin n → B) → Fin m → B) : Prop :=
  ∃ tag : Fin m → ℕ → Fin n, Maps x y tag ∧ ∀ t i,
    back t i = r.scan (t ∘ tag i) (amount x i)

end Gather

end UnitaryQFT.Preprocessing.Wired
