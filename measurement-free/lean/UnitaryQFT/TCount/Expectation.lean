import UnitaryQFT.TCount.LowerBound

/-! The expected cost can be infinite. We compare the uniform basis
average, the worst input, and a bound that holds on every run. -/
noncomputable section
namespace UnitaryQFT.TCount.Protocol
open Matrix Finset LinearQFT
open scoped ENNReal

variable {n : ℕ} {ι : Type} (P : Protocol n ι) {b : ℝ} {ε : ℝ} {g : ℕ}

/-- Average the cost of each history over the computational basis. -/
def expected : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((∑ x, P.cost x i) / Fintype.card (Word n))

/-- The expected T count for a fixed pure input. -/
def onInput (v : Ket (Word n)) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (P.t i * len (P.K i *ᵥ v)^2)

/-- The supremum over normalized inputs. -/
def worst : ℝ≥0∞ :=
  ⨆ v : {v : Ket (Word n) // len v = 1}, P.onInput v.val

theorem expected_le (hb : 0 ≤ b) : P.expected ≤ ENNReal.ofReal b ↔ P.ExpectedLE b := by
  rw [expected,ENNReal.tsum_eq_iSup_sum,iSup_le_iff]
  apply forall_congr'
  intro s
  have hn : (0:ℝ) < Fintype.card (Word n) := by positivity
  have hc (i : ι) (_ : i ∈ s) : 0 ≤ (∑ x, P.cost x i) / Fintype.card (Word n) :=
    div_nonneg (sum_nonneg fun x _ => P.cost_nn x i) hn.le
  rw [← ENNReal.ofReal_sum_of_nonneg hc, ENNReal.ofReal_le_ofReal_iff hb,
      ← Finset.sum_div, div_le_iff₀ hn, mul_comm b]

theorem expected_le_worst : P.expected ≤ P.worst := by
  by_cases hw : P.worst = ⊤
  · rw [hw]; exact le_top
  rw [← ENNReal.ofReal_toReal hw, P.expected_le ENNReal.toReal_nonneg]
  intro s
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : Word n, P.worst.toReal := by
      apply sum_le_sum; intro x _
      rw [← ENNReal.ofReal_le_iff_le_toReal hw,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => P.cost_nn x i)]
      apply le_trans _ (le_iSup (fun v : {v : Ket (Word n) // len v = 1} =>
        P.onInput v.val) ⟨basis x,len_basis x⟩)
      rw [onInput,ENNReal.tsum_eq_iSup_sum]
      exact le_iSup_of_le s le_rfl
    _ = _ := by simp

theorem worst_le_of_cap (h : ∀ i, P.t i ≤ g) : P.worst ≤ g := by
  apply iSup_le; rintro ⟨v,hv⟩
  rw [onInput, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le; intro s
  have hm := P.mass hv
  have hc (i : ι) (_ : i ∈ s) : 0 ≤ (P.t i:ℝ) * len (P.K i *ᵥ v)^2 := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hc,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ s, (g:ℝ) * len (P.K i *ᵥ v)^2 := by
      apply sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        ((hm.summable.sum_le_tsum s (fun i _ => sq_nonneg _)).trans_eq hm.tsum_eq)

/-- This version of the lower bound does not require finite expected cost. -/
theorem expected_lower (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) :
    (↑(n + precision ε : ℕ) : ℝ≥0∞) ≤ constant * P.expected := by
  by_cases h : P.expected = ⊤
  · rw [h,ENNReal.mul_top (by unfold constant; positivity)]
    exact le_top
  have hc := (P.expected_le ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal h).ge
  have hl := ENNReal.ofReal_le_ofReal (P.lower hn hε he hd hc)
  rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_toReal h,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at hl

end UnitaryQFT.TCount.Protocol
