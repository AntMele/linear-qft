import HexagonV2.Combinations.Weights

/-!
# The approximation at fixed degree and label bits

Condition on the sampler and on all trial bits. Only the routing,
checking and payment registers are averaged here.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)
open scoped Classical

variable {p q t g m D u a c n h k r e : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)

def Pointwise (t : ℕ) (P Q : Correction.Data q g × Bits T R K L → ℂ) : Prop :=
  ∀ (α β : Correction.Data q g) (b : T.Coins) (z : Trial n h p),
    ‖avg (fun w : Extra R K L × Pay.Coins (8*2^p) =>
      P (α,b,z,w) * Q (β,b,z,w)) -
      (if (T.run b).2.1 then
        let y := (T.run b).1
        7 * 2^(baseCost T y) / 2^(3*p*degree y.2) *
          contributionAt y.1 y.2 (path R h y) (Atoms.term t D α β) z
      else 0)‖ ≤ 1/(2:ℝ)^(8*2^p)

end HexagonV2.Ports
