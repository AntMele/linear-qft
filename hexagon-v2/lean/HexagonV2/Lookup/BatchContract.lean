import HexagonV2.Lookup.Contract

/-!
# Local and global queries

Each record has its own local table. All records can additionally
refer to the same global table. We test the global capacity before
using the sparse route.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

structure SparseReader (n k u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Queries n u → Coins
  expected : Queries n u → Coins
  charge : Queries n u × Coins → Coins
  verify : (Queries n u × Coins) × Word (2^u) → Bool
  width_le : width Coins ≤ c*2^u
  price_le : ∀ x, population x ≤ 2^k → price (mask x) ≤ c*population x*(u+1)^3
  computes : Computes verify (c*2^u) (c*(u+1))
  costs : Computes charge (c*2^u) (c*(u+1))
  valid : ∀ x z y, verify ((x,z),y) = true ↔
    population x ≤ 2^k ∧ Fits (mask x) (expected x) z ∧ Answers x y
  correct : ∀ x z, population x ≤ 2^k → Fits (mask x) (expected x) z → charge (x,z) = mask x

def SparseReading (c : ℕ) : Prop :=
  ∀ n k u : ℕ, n*(u+1) ≤ 2^u → 2^k*(u+1)^4 ≤ 2^u → Nonempty (SparseReader n k u c)

/-- The two flags select a live slot and then a global request. -/
abbrev Slot (v u : ℕ) := Bool × Bool × Word v × Word u
abbrev Batch (n h v u : ℕ) := Fin n → Fin (2^h) → Slot v u
abbrev Data (n v u : ℕ) := (Fin n → Word (2^v)) × Word (2^u)

variable {h v : ℕ}

def nearby (x : Batch n h v u) (i : Fin n) : Queries (2^h) v :=
  fun j => ((x i j).1 && !(x i j).2.1,(x i j).2.2.1,true)

def distant (x : Batch n h v u) : Queries (n*2^h) u :=
  fun j =>
    let i := finProdFinEquiv.symm j
    let r := x i.1 i.2
    (r.1 && r.2.1,r.2.2.2,true)

def locals (x : Batch n h v u) := ∑ i, population (nearby x i)

def globals (x : Batch n h v u) := population (distant x)

def AllSet (x : Batch n h v u) (y : Data n v u) : Prop :=
  ∀ i j, (x i j).1 = true →
    if (x i j).2.1 then bit y.2 (x i j).2.2.2.val = true
    else bit (y.1 i) (x i j).2.2.1.val = true

structure BatchReader (n h k v u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Batch n h v u → Coins
  expected : Batch n h v u → Coins
  charge : Batch n h v u × Coins → Coins
  verify : (Batch n h v u × Coins) × Data n v u → Bool
  width_le : width Coins ≤ c*(n*2^v+2^u)
  price_le : ∀ x, globals x ≤ 2^k →
    price (mask x) ≤ c*(locals x*(v+1)^3+globals x*(u+1)^3)
  computes : Computes verify (c*(n*2^v+2^u)) (c*(u+1))
  costs : Computes charge (c*(n*2^v+2^u)) (c*(u+1))
  capacity : Computes (fun x : Batch n h v u => decide (globals x ≤ 2^k))
    (c*(n*2^v+2^u)) (c*(u+1))
  valid : ∀ x z y, verify ((x,z),y) = true ↔
    globals x ≤ 2^k ∧ Fits (mask x) (expected x) z ∧ AllSet x y
  correct : ∀ x z, globals x ≤ 2^k → Fits (mask x) (expected x) z → charge (x,z) = mask x

attribute [instance] SparseReader.reg SparseReader.finite SparseReader.decEq
  BatchReader.reg BatchReader.finite BatchReader.decEq

def BatchReading (c : ℕ) : Prop :=
  ∀ n h k v u : ℕ, v ≤ u → n*2^h*(u+1) ≤ 2^u → 2^h*(v+1)^4 ≤ 2^v →
    2^k*(u+1)^4 ≤ 2^u → Nonempty (BatchReader n h k v u c)

end HexagonV2.Lookup
