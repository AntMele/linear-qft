import UnitaryQFT.Digits.Location

/-! The table is fixed before the circuit is run. Each of its bits specifies an instruction with a constant input. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


def cellRead (m p : ℕ) (i : Fin m) : Read (Requests m p) (Cell p) :=
  fun j => .inr (i,j)

theorem atCell (m p : ℕ) (i : Fin m) :
    Reads (cellRead m p i) (fun z => z i) := fun _ _ => rfl

def given (m p q : ℕ) (f : Word q → Bool) : Read (Requests m p) (Word (2^q)) :=
  fun j => .inl (f (asWord j))

theorem given_reads (m p q : ℕ) (f : Word q → Bool) :
    Reads (given m p q f) (fun _ => bitsFor f) := by
  intro x j
  change bit (bitsFor f) j.val = f (asWord j)
  rw [bitsFor,bit_cast _ j.isLt,fromBits_bit _ j.isLt]
  rfl

def supplied (m p q : ℕ) (f : Word q → Bool) :
    Code (fun _ : Requests m p => bitsFor f) (6*2^q) :=
  ⟨Plan.fromRead (wordOrder _) (given m p q f),Plan.read_has (given_reads m p q f) _,
    Plan.read_cost _ _⟩

def addressList (m p a b : ℕ) :
    Code (fun z : Requests m p => address a b ∘ z) (m*(22000*(p+a+b+1))) := by
  let c (i : Fin m) := (addressCode p a b).pre (atCell m p i) (cellOrder p)
  apply (gather (Index.fin m) (wordOrder (3+(a+b)))
    (v:=fun i (z : Requests m p) => address a b (z i)) c).weaken
  exact Nat.mul_le_mul_left m (by omega)

def validList (m p a b : ℕ) :
    Code (fun z : Requests m p => covers a b ∘ z) (m*(930000*(p+1))) := by
  let c (i : Fin m) := (coversCode p a b).pre (atCell m p i) (cellOrder p)
  apply (vector (Index.fin m) (v:=fun i (z : Requests m p) => covers a b (z i)) c).weaken
  exact Nat.mul_le_mul_left m (by omega)

def markList (m p r : ℕ) :
    Code (fun z : Requests m p => mark r ∘ z) (m*(930000*(p+1))) := by
  let c (i : Fin m) := (coversCode p r r).inv.pre (atCell m p i) (cellOrder p)
  apply (vector (Index.fin m) (v:=fun i (z : Requests m p) => mark r (z i)) c).weaken
  exact Nat.mul_le_mul_left m (by omega)

def supplyCost (m p s w r : ℕ) :=
  6*2^(3+(s+w)) + (m*(930000*(p+1))+m*(22000*(p+s+w+1))) +
    (6*2^(3+(r+r)) + m*(22000*(p+r+r+1)))

def supply (t : Data) (m p s w r : ℕ) :
    Code (prepare t s w r (m:=m) (p:=p)) (supplyCost m p s w r) := by
  let b := supplied m p _ (tableBit t p s w)
  let d := supplied m p _ (tableBit t p r r)
  let e := (markList m p r).both (addressList m p s w)
  let f := addressList m p r r
  exact ⟨(b.plan.pair e.plan).pair (d.plan.pair f.plan),
    (b.correct.pair e.correct).pair (d.correct.pair f.correct),
    (b.cost.pair e.cost).pair (d.cost.pair f.cost)⟩

end Digits

end UnitaryQFT.Preprocessing.Wired
