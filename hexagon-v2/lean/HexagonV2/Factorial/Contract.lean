import HexagonV2.Factorial.Average
import HexagonV2.Factorial.Cost
import HexagonV2.Lookup.Contract

/-!
# A verified checker for the factorial sampler

The comparator network handles only groups that span more than one
row. The mask depends on the headers alone. The values of the specified
bits may also depend on the independent draws.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- Occupancy, group number, degree, filler length and rank. -/
abbrev Meta (p : ℕ) := Bool × Word p × Header p

def describe (j J : Counts g p) (addr : Labels g n p) (t : Fin n) : Meta p :=
  match addr t with
  | none => (false,0,0,0,0)
  | some (r,i) => (true,i.val,j i,J i,r)

/-- Each group asks for just enough rows for the longer of its two lists. -/
def Sized (H : ℕ) (j J d : Counts g p) : Prop :=
  ∀ i, (d i).val = (max (j i).val (J i).val + H - 1) / H

abbrev Batch (n p H : ℕ) := (Fin n → Meta p) × (Fin n → Draws p H)

structure Checker (n p H c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : (Fin n → Meta p) → Coins
  expected : Batch n p H → Coins
  run : Batch n p H × Coins → Bool × Coins
  width_le : width Coins ≤ c*n*(p+1)^3
  computes : Computes run (c*n*(H*(p+1)+(p+1)^3)) (c*(p+1))
  price_le : ∀ {g : ℕ} (j J d : Counts g p) (addr : Labels g n p),
    Requested d addr → Sized H j J d →
    price (mask (describe j J addr)) ≤ c*(2*(total j + total J) / H)*(p+1)^3
  valid : ∀ {g : ℕ} (j J d : Counts g p) (addr : Labels g n p) z w, g ≤ 2^p →
    Requested d addr → Sized H j J d →
    ((run ((describe j J addr,z),w)).1 = true ↔
      Fits (mask (describe j J addr)) (expected (describe j J addr,z)) w ∧ works j J addr z)
  correct : ∀ x w, Fits (mask x.1) (expected x) w → (run (x,w)).2 = mask x.1

attribute [instance] Checker.reg Checker.finite Checker.decEq

def Checking (c : ℕ) : Prop :=
  ∀ {p k h : ℕ}, k ≤ 2*p → h ≤ p → Nonempty (Checker (2^k) p (2^h) c)

end HexagonV2.Factorial
