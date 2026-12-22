import HexagonV2.Ports.Setup
import HexagonV2.Expansion.Weight
import HexagonV2.Transport.Degrees

/-!
# Reading batch headers and payloads

The same choices route the group headers and the contents of the
record. The header pass has an empty payload.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def asMeta (z : Bool × Word p × Bucket p Unit) : Meta p :=
  (z.1,z.2.2.2.1,z.2.2.1.1,z.2.2.1.2,z.2.1)

def metadata (z : Replicate.Data n p (Bucket p Unit)) : Fin n → Meta p :=
  fun i => asMeta (z.1 i,z.2 i)

def routed (addr : Labels m n p) (y : Fin m → A) : Fin n → A :=
  fun i => ((addr i).map (fun v => y v.2)).getD (zeros A)

def heads (R : Replicator m n p k c) (h : ℕ) (z : Degrees m p × R.Coins) :
    (Fin n → Meta p) × Bool × R.Coins :=
  let v := R.batch h ((z.1,fun _ => ()),z.2)
  (metadata v.1,v.2)

def payload (R : Replicator m n p k c) (h : ℕ) (A : Type) [Reg A] [Fintype A]
    [DecidableEq A] (z : (Degrees m p × (Fin m → A)) × R.Coins) : Fin n → A :=
  fun i => ((R.batch h z).1.2 i).2.2.2

def HeadsCost (c C : ℕ) : Prop :=
  ∀ {m n p k h : ℕ} (R : Replicator m n p k c), m ≤ 2^k → k ≤ p → h ≤ p →
    Computes (heads R h) (C * 2^k * (p+1)) (C * (p+1))

def PayloadCost (c C : ℕ) : Prop :=
  ∀ {m n p k h : ℕ} (R : Replicator m n p k c), m ≤ 2^k → k ≤ p → h ≤ p →
    ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
      Computes (payload R h A) (C * 2^k * (width A+p+1))
        (C * (p + Nat.clog 2 (width A) + 1))

end HexagonV2.Ports
