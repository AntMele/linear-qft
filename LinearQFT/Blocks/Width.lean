import LinearQFT.Blocks.Layout
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Pi.Bounds

/-! Block count, number of resource states and accuracy for the choice in Lemma III.1. -/

noncomputable section
namespace LinearQFT.Blocks
open scoped Real

variable {b n L : ℕ} {δ : ℝ}

theorem Layout.count (s : Layout b n L) : L = ⌈(n:ℝ) / b⌉₊ := by
  obtain ⟨hl,_,hb,ht,hu⟩ := s.dimensions
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · have hh : ((L-1:ℕ):ℝ) < (n:ℝ) / b :=
      (lt_div_iff₀ hb').mpr (by exact_mod_cast ht)
    have hh' : L-1 < ⌈(n:ℝ) / b⌉₊ := by exact_mod_cast hh.trans_le (Nat.le_ceil _)
    omega
  · exact Nat.ceil_le.mpr <| (div_le_iff₀ hb').mpr (by exact_mod_cast hu)

theorem Layout.linear (s : Layout b n L) (hb : b ≤ n) : b * copies L ≤ 3*n := by
  rw [mul_comm]
  have := s.copies_bound
  omega

def width (n : ℕ) (δ : ℝ) : ℕ := min n ⌈Real.logb 2 (2*π*n/δ)⌉₊

theorem width_pos (hn : 0 < n) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    0 < width n δ := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine lt_min hn (Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) ?_))
  rw [lt_div_iff₀ hδ, one_mul]
  nlinarith [Real.pi_gt_three]

theorem width_le (n : ℕ) (δ : ℝ) : width n δ ≤ n := min_le_left _ _

theorem Layout.error_le (s : Layout b n L) : truncError b L ≤ 2*π*n/2^b := by
  unfold truncError oneError
  rw [← mul_div_assoc, mul_comm _ (2*π)]
  have he : ((L-2:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le L 2).trans s.count_le
  gcongr

theorem Layout.target (s : Layout (width n δ) n L) (hδ : 0 < δ) :
    Near s.approx (qft n) δ := by
  refine s.error.mono ?_
  by_cases hb : width n δ = n
  · have h := s.dimensions
    rw [hb] at h
    have hl : L = 1 := by
      by_contra e
      have ht := Nat.mul_le_mul_right n (show 1 ≤ L-1 by omega)
      omega
    simp [truncError, hl, hδ.le]
  · have hn := s.dimensions.2.1
    have h : Real.logb 2 (2*π*n/δ) ≤ (width n δ : ℝ) := by
      unfold width at *
      rw [min_eq_right (by omega)]
      exact Nat.le_ceil _
    have he := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < 2*π*n/δ)).mp h
    rw [Real.rpow_natCast, div_le_iff₀ hδ, mul_comm _ δ] at he
    exact s.error_le.trans ((div_le_iff₀ (by positivity)).mpr he)

end LinearQFT.Blocks
