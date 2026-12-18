import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
Lengths in the random-access model. One bit is enough to represent zero.
Using the integer length lets us state all resource bounds with natural
number constants, even for the finite-size estimates.
-/

noncomputable section
namespace LinearQFT
open Filter Asymptotics

def bits (n : ℕ) := Nat.log 2 n + 1

variable {m n k : ℕ}

theorem bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _
theorem bits_one (n : ℕ) : 1 ≤ bits n := bits_pos _
theorem bits_mono (h : m ≤ n) : bits m ≤ bits n :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

theorem bits_fit (n : ℕ) : n < 2 ^ bits n := Nat.lt_pow_succ_log_self (by decide) _

theorem bits_le (hk : 0 < k) (h : n < 2^k) : bits n ≤ k := by
  by_cases hn : n = 0
  · simpa [bits, hn] using hk
  by_contra he
  have hh : k ≤ Nat.log 2 n := by unfold bits at he; omega
  exact h.not_ge ((Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self _ hn))

theorem bits_add (n m : ℕ) : bits (n+m) ≤ max (bits n) (bits m) + 1 := by
  apply bits_le (by omega)
  rw [pow_succ]
  have h := (bits_fit n).trans_le (Nat.pow_le_pow_right (by decide)
    (le_max_left (bits n) (bits m)))
  have ht := (bits_fit m).trans_le (Nat.pow_le_pow_right (by decide)
    (le_max_right (bits n) (bits m)))
  omega

theorem bits_mul (n m : ℕ) : bits (n*m) ≤ bits n + bits m := by
  refine bits_le (by have := bits_pos m; omega) ?_
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (bits_fit _) (bits_fit _)

theorem bits_pow (n k : ℕ) : bits (n^k) ≤ k*bits n+1 := by
  apply bits_le (by omega)
  rw [pow_succ, mul_comm k, pow_mul]
  have h := Nat.pow_le_pow_left (bits_fit n).le k
  have := Nat.pow_pos (a := 2 ^ bits n) (n := k) (by positivity)
  omega

theorem bits_log (hn : 2 ≤ n) : (bits n : ℝ) ≤ 2 * Real.logb 2 n := by
  have hh : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  rw [bits,Nat.cast_add,Nat.cast_one]
  linarith [show (1:ℝ) ≤ Nat.log 2 n by exact_mod_cast hh]

theorem bits_bigO : (fun n : ℕ => (bits n : ℝ)) =O[atTop] (fun n => Real.log n) := by
  apply IsBigO.of_bound (2 / Real.log 2)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast
    (by omega : 1 ≤ n))), div_mul_eq_mul_div, mul_comm (2:ℝ), mul_div_right_comm]
  simpa only [Real.logb, mul_comm] using bits_log hn

/-- Every fixed polynomial in the address length is eventually smaller
than the linear operation budget. -/
theorem bits_pow_eventually (k : ℕ) : ∀ᶠ n in atTop, bits n ^ k ≤ n := by
  have hl := (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k)).def
    (by positivity : 0 < (2:ℝ)⁻¹ ^ k)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hl] with n hn h
  have hb : 0 ≤ Real.logb 2 (n:ℝ) := by linarith [bits_log hn, Nat.cast_nonneg (α := ℝ) (bits n)]
  simp only [id,Real.norm_of_nonneg (pow_nonneg hb k),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
  have he := pow_le_pow_left₀ (by positivity) (bits_log hn) k
  rw [mul_pow] at he
  have he := he.trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^k))
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_pow, one_mul] at he
  exact_mod_cast he

end LinearQFT
