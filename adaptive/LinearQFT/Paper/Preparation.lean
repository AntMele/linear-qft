import LinearQFT.Accuracy.Cost
import LinearQFT.Paper.Decoding

/-!
Lemma IV.1. The error concerns all Q outputs jointly. We state the peak
as output space plus scratch space, so the output registers are visible.
The classical cost in the lemma covers the checks and decoding.
-/

namespace LinearQFT
open Factory Decoder Circuit AccuracyBounds

def PreparationBound (S : Setup) (E : Explicit S.family) (p Q : ℕ) (ε : ℝ) : Prop :=
    let m := S.batch p Q ε
    let B := S.count p Q ε
    let F := S.execute ε (outputs p Q)
    (m:ℝ) ≤ (Scaling.batchFactor S 0 : ℝ) * (2 * Real.logb 2 (p*((Q:ℝ)+1)/ε)) ∧
    Q ≤ B*(2*S.rows p Q ε) ∧ B*m ≤ 2*Q+m ∧
    F.TP ∧ TraceLE (F.act (pureState (blank p Q)) - pureState (clean p Q)) ε ∧
    Program (max 3 (p+1)) F ((costFactor S.band S.family.d+6)*(Q*p+m*p^2))
      (Q*(2*p)+(3*m*p+3*p)) (randomBits Q m p) ∧
    E.factoryTime Q p (S.need p Q ε) ≤ E.factoryCharge Q p m

theorem choi_preparation (S : Setup) (E : Explicit S.family)
    {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    PreparationBound S E p Q ε := by
  have hc := preparation_program S Q ε hp
  exact ⟨batch_log S hp hQ hε h1,S.enough _ _ _,S.produced _ _ _,hc.tp,
    joint_preparation S Q hp hε,hc.mono (factory_bound _ _) le_rfl le_rfl,
    factory_time E Q p _ hp⟩

end LinearQFT
