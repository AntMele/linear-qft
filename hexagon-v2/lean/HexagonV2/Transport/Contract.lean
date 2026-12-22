import UnitaryQFT.Replicate.Produce
import HexagonV2.Physical.Compute
import HexagonV2.Marks.Cylinder

/-!
# Ranked copies and sparse compaction

The address of each output row depends only on the multiplicities or
the input marks. This gives a common route on the two sides of the
tested unitary. A mask records which routing bits a valid guess fixes.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

abbrev Counts (m p : ℕ) := Fin m → Word p

def total (x : Counts m p) : ℕ := ∑ i, (x i).val

def load (x : Counts m p) (y : Fin m → A) : Replicate.Data m p A :=
  (fun _ => true, fun i => (x i,y i))

def rows (addr : Fin n → Option I) (y : I → A) : Replicate.Rows n A :=
  (fun j => (addr j).isSome,fun j => ((addr j).map y).getD (zeros A))

abbrev Labels (m n p : ℕ) := Fin n → Option (Word p × Fin m)

def ranked (addr : Labels m n p) (y : Fin m → A) : Replicate.Data n p A :=
  rows addr (fun z => (z.1,y z.2))

def Requested (x : Counts m p) (addr : Labels m n p) : Prop :=
  ∀ {T : Type} [AddCommMonoid T] (f : Word p × Fin m → T),
    (∑ j, ((addr j).map f).getD 0) = ∑ i, ∑ r ∈ range (x i).val, f (r,i)

def Packed (x : Marks m) (addr : Fin n → Option (Fin m)) : Prop :=
  ∀ {T : Type} [AddCommMonoid T] (f : Fin m → T),
    (∑ j, ((addr j).map f).getD 0) = ∑ i, if x i then f i else 0

def time (c k w : ℕ) := c * (k + Nat.clog 2 w + 1)

structure Replicator (m n p k c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  labels : Counts m p → Labels m n p
  mask : Counts m p → Coins
  expected : Counts m p → Coins
  run : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    (Counts m p × (Fin m → A)) × Coins → Replicate.Data n p A × Bool × Coins
  width_le : width Coins ≤ c * 2^k
  price_le : ∀ x, total x ≤ 2^k → price (mask x) ≤ c * total x
  requested : ∀ x, total x ≤ 2^k → Requested x (labels x)
  computes : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    Computes (run A) (c * 2^k * (p + width A + k + 1)) (time c k (p + width A))
  valid : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A] (x : Counts m p) y z, total x ≤ 2^k →
    ((run A ((x,y),z)).2.1 = true ↔ Fits (mask x) (expected x) z)
  correct : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A] (x : Counts m p) y z, total x ≤ 2^k →
    Fits (mask x) (expected x) z →
      run A ((x,y),z) = (ranked (labels x) y,true,mask x)

structure Compressor (m n k u c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  labels : Marks m → Fin n → Option (Fin m)
  mask : Marks m → Coins
  expected : Marks m → Coins
  run : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    Replicate.Rows m A × Coins → Replicate.Rows n A × Bool × Coins
  width_le : width Coins ≤ c * 2^u
  price_le : ∀ x, (support x).card ≤ 2^k → price (mask x) ≤ c * (support x).card * (u+1)
  packed : ∀ x, (support x).card ≤ 2^k → Packed x (labels x)
  computes : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    Computes (run A) (c * 2^u * (width A + u + 1)) (time c u (width A))
  valid : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A] (x : Marks m) y z, (support x).card ≤ 2^k →
    ((run A ((x,y),z)).2.1 = true ↔ Fits (mask x) (expected x) z)
  correct : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A] (x : Marks m) y z, (support x).card ≤ 2^k →
    Fits (mask x) (expected x) z →
      run A ((x,y),z) = (rows (labels x) y,true,mask x)

attribute [instance] Replicator.reg Replicator.finite Replicator.decEq
  Compressor.reg Compressor.finite Compressor.decEq

structure Family (s c : ℕ) where
  replicate : ∀ (m p k : ℕ), m ≤ 2^k → Replicator m (2^s * 2^k) p k c
  compress : ∀ (m k u : ℕ), k ≤ u → m ≤ 2^u → Compressor m (2^s * 2^k) k u c

end HexagonV2.Transport
