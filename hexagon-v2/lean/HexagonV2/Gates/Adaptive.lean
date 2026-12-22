import UnitaryQFT.TCount.Optimal

/-!
# Optimal expected T count

The infima range over the full adaptive model of terminating histories.
The upper bound is attained as a bound by a finite protocol, whereas
the lower bound allows unbounded costs on individual histories.
-/
noncomputable section
namespace HexagonV2
open LinearQFT UnitaryQFT UnitaryQFT.TCount
open scoped ENNReal

def averageCosts (n : ℕ) (ε : ℝ) : Set ℝ≥0∞ :=
  {x | ∃ (ι : Type) (P : Protocol n ι),
    Process.diamond P.channel (fourierChannel n) ≤ ε ∧ P.expected = x}

def worstCosts (n : ℕ) (ε : ℝ) : Set ℝ≥0∞ :=
  {x | ∃ (ι : Type) (P : Protocol n ι),
    Process.diamond P.channel (fourierChannel n) ≤ ε ∧ P.worst = x}

/-- Both optimizations, over protocols with the same diamond error. -/
theorem expected_T :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      let size := n + precision ε
      (size : ℝ≥0∞) / TCount.constant ≤ sInf (averageCosts n ε) ∧
      sInf (averageCosts n ε) ≤ sInf (worstCosts n ε) ∧
      sInf (worstCosts n ε) ≤ (↑(C * size : ℕ) : ℝ≥0∞) ∧
      ∃ (ι : Type) (_ : Fintype ι) (P : Protocol n ι),
        Process.diamond P.channel (fourierChannel n) ≤ ε ∧
          ∀ i, P.t i ≤ C * size := by
  obtain ⟨C,h⟩ := optimal_adaptive_T
  refine ⟨C,fun n hn ε hp he => ?_⟩
  obtain ⟨_,⟨ι,hi,P,hd,hcap,hw⟩,hl⟩ := h n hn ε hp he
  refine ⟨le_sInf ?_,le_sInf ?_,sInf_le_of_le ⟨ι,P,hd,rfl⟩ hw,
    ι,hi,P,hd,hcap⟩
  · rintro _ ⟨κ,Q,hq,rfl⟩
    exact (ENNReal.div_le_iff' (by unfold TCount.constant; positivity)
      (ENNReal.natCast_ne_top _)).mpr (hl κ Q hq).1
  · rintro _ ⟨κ,Q,hq,rfl⟩
    exact sInf_le_of_le ⟨κ,Q,hq,rfl⟩ (hl κ Q hq).2

end HexagonV2
