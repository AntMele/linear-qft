import UnitaryQFT.TCount.Finite
import UnitaryQFT.Reduction

/-! No additive loss remains, including at fixed n and ε approaching 1. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ} {ι : Type} {ε C : ℝ}

def constant : ℕ := 112 + 71 * (624 * 2^66)

theorem Protocol.lower (P : Protocol n ι) (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) (hc : P.ExpectedLE C) :
    ((n + precision ε : ℕ):ℝ) ≤ constant * C := by
  have hn' := P.average_linear (by omega) he hd hc
  have hp := P.average_log hn hε hd hc
  have h0 : 0 ≤ C := by
    have hh := hc ∅
    simp only [sum_empty] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hlo : 1 ≤ 624 * (2:ℝ)^66 * C := by
    by_cases h : n ≤ 66
    · have hq := P.finite_bound hn he hd hc
      rw [card_word,Nat.cast_pow,Nat.cast_ofNat] at hq
      exact hq.trans (by gcongr; norm_num)
    have h' : (67:ℝ) ≤ n := by exact_mod_cast (show 67 ≤ n by omega)
    linarith
  have hc' : (precision ε:ℝ) ≤ Real.logb 2 (1/ε) + 1 := by
    have hlog : 0 ≤ Real.logb 2 (1/ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr he.le)
    exact (Nat.ceil_lt_add_one hlog).le
  unfold constant
  push_cast
  linarith
