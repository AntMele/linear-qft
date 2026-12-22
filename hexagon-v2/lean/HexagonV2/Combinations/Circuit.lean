import HexagonV2.Combinations.Weights
import HexagonV2.Routed.Amounts

/-!
# The two diagonal factors of a correction

Both factors see the same uniform bits. Only the first checks the
route, order and probability. The second reads the output table.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}

open HexagonV2.Lookup HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)
  (F : ∀ S, Bank S p q t g m D u b)


/-- The two degree strings are computed from the first bank of bits. -/
def records (z : Bits T R K L) : Records n (2^h) p :=
  ((heads R h ((T.run z.1).1, z.2.2.1.1)).1, z.2.1.1)

def sorted (z : Bits T R K L) : Bool × K.Coins :=
  K.run (((records T R K L z).1, z.2.1.2), z.2.2.1.2.1)

def ticket (q : ℕ) (S : Side) (z : Bits T R K L) :=
  (questions S q D u (records T R K L z), z.2.2.1.2.2 S)

def receipts (q : ℕ) (z : Bits T R K L) : Masks T R K L :=
  ((T.run z.1).2.2,
    labels (records T R K L z),
    (heads R h ((T.run z.1).1, z.2.2.1.1)).2.2,
    (sorted T R K L z).2,
    fun S => L.charge (ticket T R K L q S z))

def approve (q : ℕ) (z : Bits T R K L) :=
  Pay.approve (dueWord q (records T R K L z), receipts T R K L q z, z.2.2.2)

def validDraw (q : ℕ) (z : Bits T R K L) : Bool :=
  (T.run z.1).2.1 && (heads R h ((T.run z.1).1, z.2.2.1.1)).2.1 &&
    (sorted T R K L z).1 && approve T R K L q z

def deliver (S : Side) (v : Correction.Data q g × Bits T R K L) :
    Lookup.Data n (D+2) u :=
  (payload R h (Word (2^(D+2))) (((T.run v.2.1).1, ((F S).make v.1).1),v.2.2.2.1.1),
    ((F S).make v.1).2)

def test (S : Side) (v : Correction.Data q g × Bits T R K L) :=
  L.verify (ticket T R K L q S v.2, deliver T R K L F S v)

def inputTest (v : Correction.Data q g × Bits T R K L) :=
  validDraw T R K L q v.2 && test T R K L F .low v && test T R K L F .digit v

def before (v : Correction.Data q g × Bits T R K L) : ℂ :=
  if inputTest T R K L F v then dots q t g D (records T R K L v.2) else 0

def after (v : Correction.Data q g × Bits T R K L) : ℂ :=
  if test T R K L F .high v then 1 else 0

end HexagonV2.Ports
