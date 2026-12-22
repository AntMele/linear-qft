import HexagonV2.Integration.Pointwise
import UnitaryQFT.Crossing.Uniform

/-!
# Removing the conditioning on degrees and trials

A uniform bound on the conditional errors also bounds the error after
averaging. In particular no factor counting trials enters this bound.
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

theorem average_error {A : Type} [Fintype A] {f r : A → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, ‖f a - r a‖ ≤ ε) : ‖avg f - avg r‖ ≤ ε := by
  have he : avg f - avg r = avg (fun a => f a - r a) := by
    rw [avg,avg,avg,sum_sub_distrib,sub_div]
  rw [he]
  exact Crossing.avg_norm _ ε hε h

theorem conditional_error {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty B] [Nonempty C] (f : A × B × C → ℂ) (ok : A → Bool)
    (v : A → B → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, ‖avg (fun c => f (a,b,c)) - (if ok a then v a b else 0)‖ ≤ ε) :
    ‖avg f - avg (fun a => if ok a then avg (v a) else 0)‖ ≤ ε := by
  rw [avg_pairs]
  refine average_error hε fun a => ?_
  have he : (if ok a then avg (v a) else 0) =
      avg (fun b => if ok a then v a b else 0) := by
    cases ok a <;> simp [avg_constant]
  rw [avg_pairs,he]
  exact average_error hε (h a)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)

def weightedTrial (h t D : ℕ) (α β : Correction.Data q g)
    (y : Transport.Degrees m p) (z : Trial n h p) : ℂ :=
  7 * 2^(baseCost T y) / 2^(3*p*degree y.2) *
    contributionAt y.1 y.2 (path R h y) (Atoms.term t D α β) z

variable {T R K L} {P Q : Correction.Data q g × Bits T R K L → ℂ}

theorem averaged (hw : Pointwise T R K L t P Q) (α β : Correction.Data q g) :
    ‖avg (fun z => P (α,z) * Q (β,z)) -
      avg (fun b => if (T.run b).2.1 then
        avg (weightedTrial T R h t D α β (T.run b).1) else 0)‖ ≤
      1/(2:ℝ)^(8*2^p) := by
  letI : Nonempty (Trial n h p) := ⟨zeros _⟩
  letI : Nonempty (Extra R K L × Pay.Coins (8*2^p)) := ⟨zeros _⟩
  exact conditional_error (A:=T.Coins) (B:=Trial n h p)
    (C:=Extra R K L × Pay.Coins (8*2^p)) (fun z => P (α,z) * Q (β,z))
    (fun b => (T.run b).2.1) (fun b => weightedTrial T R h t D α β (T.run b).1)
    (by positivity) (hw α β)

end HexagonV2.Ports
