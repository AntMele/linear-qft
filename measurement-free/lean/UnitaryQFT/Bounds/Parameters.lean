import UnitaryQFT.Circuit.Overlap

/-! Section V. The precision parameter m may be any integer for which
2⁻ᵐ ≤ ε. The block size is the next power of two, even when it exceeds n. -/

namespace UnitaryQFT
open LinearQFT LinearQFT.Blocks
open scoped Real

def bits (n m : ℕ) := m + Nat.clog 2 (2*n)
def blockSize (C n m : ℕ) := 2 ^ Nat.clog 2 (C * bits n m)
noncomputable def tolerance (n m : ℕ) : ℝ := 1 / 2 ^ (bits n m + 4)

variable {C n b L m : ℕ} {ε : ℝ}

theorem bit_range (hn : 0 < n) (m : ℕ) : 1 ≤ bits n m ∧ bits n m ≤ m+n := by
  have hh : 2*n ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have hl := Nat.clog_pos (b := 2) (n := 2*n) (by decide) (by omega)
  have hu := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
  unfold bits
  omega

theorem block_range (hC : 5 ≤ C) (hn : 0 < n) (m : ℕ) :
    C * bits n m ≤ blockSize C n m ∧ blockSize C n m ≤ 2*C * bits n m := by
  have h : 1 < C * bits n m :=
    lt_of_lt_of_le (by decide : 1 < 5*1) (Nat.mul_le_mul hC (bit_range hn m).1)
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _, ?_⟩
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  have hp := Nat.clog_pos (by decide : 1 < 2) h
  unfold blockSize
  rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]
  linarith

theorem call_bound (s : Layout b n L) :
    calls L ≤ 2*n ∧ calls L * (2*b) ≤ 4*n + 2*b := by
  have h := s.dimensions.1
  have hl := s.count_le
  have hc : calls L ≤ copies L := by unfold calls copies; omega
  have hh := (Nat.mul_le_mul_right b hc).trans s.copies_bound.2
  rw [← mul_assoc, mul_comm (calls L), mul_assoc]
  unfold calls at *
  omega

theorem tolerance_pos (n m : ℕ) : 0 < tolerance n m := by unfold tolerance; positivity

theorem precision_budget (hm : 1 / (2:ℝ)^m ≤ ε) (n : ℕ) :
    (n:ℝ) * tolerance n m ≤ ε/32 := by
  have h : 2 * (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 (2*n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 32))
  unfold tolerance bits
  rw [pow_add, pow_add]
  field_simp
  linarith

theorem error_budget (s : Layout b n L) (hb : bits n m + 4 ≤ b)
    (hm : 1 / (2:ℝ)^m ≤ ε) :
    calls L * tolerance n m + truncError b L ≤ ε/2 := by
  have h := precision_budget hm n
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hm
  have h₁ : (calls L:ℝ) * tolerance n m ≤ 2 * n * tolerance n m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (call_bound s).1) (tolerance_pos _ _).le
  have h₂ : truncError b L ≤ 8 * n * tolerance n m := by
    refine s.error_le.trans ?_
    unfold tolerance
    rw [← mul_div_assoc, mul_one]
    have hπ : 2 * π ≤ 8 := by linarith [Real.pi_lt_four]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg _))
      (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
  linarith

end UnitaryQFT
