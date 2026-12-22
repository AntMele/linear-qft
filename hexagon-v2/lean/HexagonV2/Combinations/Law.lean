import HexagonV2.Combinations.Budget

/-!
# Target value for each fixed sample

Unused bits have no effect. Every bit that is prescribed by a
successful route contributes to the exponent of the probability.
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


def good (t D : ℕ) (α β : Correction.Data q g) (y : Transport.Degrees m p)
    (z : Trial n h p) :=
  clean t D α β (book R y z) ∧ works y.1 y.2 (path R h y) z.2

def effect (t : ℕ) (α β : Correction.Data q g) (y : Transport.Degrees m p)
    (z : Trial n h p) (w : Extra R K L × Pay.Coins (8*2^p)) : ℂ :=
  if good R t D α β y z ∧ within q D k u (book R y z) ∧
     Fits (extraMask R K L q y z) (extraTarget R K L q y z) w.1 ∧
     Pay.accept (fullCost T R K L q y z) (due q (book R y z)) w.2 = true
  then dots q t g D (book R y z) else 0

end HexagonV2.Ports
