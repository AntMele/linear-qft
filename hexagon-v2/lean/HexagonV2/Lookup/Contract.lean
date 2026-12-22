import HexagonV2.Lookup.Table

/-!
# Verified sorts and repeated bit queries

A valid transcript agrees with a prescribed string on exactly the
positions selected by its mask. In a read, the transcript depends on
the queries and proposed answers alone. The table enters only the
last comparison.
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

structure Guess (A : Type) [Reg A] [DecidableEq A] (n u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Table A n → Coins
  expected : Table A n → Coins
  run : Bool × Coins → Table A n × Bool × Coins
  width_le : width Coins ≤ c*n*(u+1)
  price_le : ∀ x, price (mask x) ≤ c*population x*(u+1)
  fixed : ∀ x y, Same x y → mask x = mask y
  computes : Computes run (c*n*(u+1)) (c*(u+1))
  clean : ∀ z, Canonical (run z).1
  valid : ∀ x z, Canonical x → (run (busy x,z)).1 = x → (run (busy x,z)).2.1 = true →
    Fits (mask x) (expected x) z
  correct : ∀ x z, Canonical x → Fits (mask x) (expected x) z →
    run (busy x,z) = (x,true,mask x)

structure Sorter (A : Type) [Reg A] [DecidableEq A] (f : A → Word q) (n u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  sorted : Table A n → Table A n
  mask : Table A n → Coins
  expected : Table A n → Coins
  run : Table A n × Coins → Table A n × Bool × Coins
  perm : ∀ x, Permutes (trim x) (sorted x)
  ordered : ∀ x, Monotone (countKey (markedKey f) (sorted x))
  width_le : width Coins ≤ c*n*(u+1)^3
  price_le : ∀ x, price (mask x) ≤ c*population x*(u+1)^3
  fixed : ∀ x y, Same x y → mask x = mask y
  computes : Computes run (c*n*(u+1)^3) (c*(u+1))
  valid : ∀ x z, (run (x,z)).2.1 = true ↔ Fits (mask x) (expected x) z
  correct : ∀ x z, Fits (mask x) (expected x) z →
    run (x,z) = (sorted x,true,mask x)

abbrev Queries (n u : ℕ) := Table (Word u × Bool) n

def Answers (x : Queries n u) (y : Word (2^u)) :=
  ∀ i, (x i).1 = true → bit y (x i).2.1.val = (x i).2.2

structure Reader (n u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Queries n u → Coins
  expected : Queries n u → Coins
  charge : Queries n u × Coins → Coins
  verify : (Queries n u × Coins) × Word (2^u) → Bool
  width_le : width Coins ≤ c*2^u
  price_le : ∀ x, price (mask x) ≤ c*population x*(u+1)^3
  computes : Computes verify (c*2^u) (c*(u+1))
  costs : Computes charge (c*2^u) (c*(u+1))
  valid : ∀ x z y, verify ((x,z),y) = true ↔ Fits (mask x) (expected x) z ∧ Answers x y
  correct : ∀ x z, Fits (mask x) (expected x) z → charge (x,z) = mask x

attribute [instance] Guess.reg Guess.finite Guess.decEq Sorter.reg Sorter.finite Sorter.decEq
  Reader.reg Reader.finite Reader.decEq

def Sorting (K c : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {k u q : ℕ} (f : A → Word q),
    k ≤ u → width A ≤ u → q ≤ u → Computes f (K*(u+1)) (K*(u+1)) →
    Nonempty (Sorter A f (2^k) u c)

def Reading (c : ℕ) : Prop :=
  ∀ n u : ℕ, n*(u+1)^4 ≤ 2^u → Nonempty (Reader n u c)

end HexagonV2.Lookup
