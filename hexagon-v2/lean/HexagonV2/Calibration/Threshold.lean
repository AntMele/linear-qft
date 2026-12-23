import HexagonV2.Correction.Normalize

/-!
# Rounding a noisy success probability

The threshold is an integer computed from a rational estimate. Two guard bits
allow nearest-integer rounding even when the estimate and the true probability
lie on opposite sides of a rounding boundary. Clipping also handles estimates
just outside the promised interval.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

variable {p a : ℕ} {u : ℚ} {z : ℝ}

/-- The bounds used in a single amplification step. -/
structure Valid (p a : ℕ) (z : ℝ) : Prop where
  le : a ≤ 2^p
  approx : |fraction p a * z - 1/2| ≤ 1/(2:ℝ)^p

theorem Valid.unit (h : Valid p a z) : fraction p a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold fraction; positivity, (div_le_one (by positivity : 0 < (2:ℝ)^p)).mpr
    (by exact_mod_cast h.le)⟩

theorem exact_valid (p : ℕ) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    Valid p (acceptance p z) z :=
  ⟨(rounding p hz).1,(rounding p hz).2.2⟩

def clip (u : ℚ) : ℚ := min 1 (max (1/2) u)

def threshold (p : ℕ) (u : ℚ) : ℕ :=
  ⌊(2:ℚ)^p / (2*clip u) + 1/2⌋₊

theorem clipped (u : ℚ) : (clip u:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := by
  unfold clip
  push_cast
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem clip_error (u : ℚ) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    |(clip u:ℝ)-z| ≤ |(u:ℝ)-z| := by
  unfold clip
  push_cast
  rcases hz with ⟨hl,hu⟩
  rw [abs_le]
  have h := abs_le.mp (le_refl |(u:ℝ)-z|)
  rw [min_def,max_def]
  split_ifs <;> constructor <;> linarith

private theorem nearest (p : ℕ) (u : ℚ) :
    threshold p u ≤ 2^p ∧
    |fraction p (threshold p u) - 1/(2*(clip u:ℝ))| ≤ 1/(2:ℝ)^(p+1) := by
  have hc : (1/2:ℚ) ≤ clip u := le_min (by norm_num) (le_max_left _ _)
  have hc' : (0:ℚ) < clip u := by linarith
  have hn : (0:ℚ) ≤ 2^p / (2*clip u) + 1/2 := by positivity
  have hh : threshold p u < 2^p+1 := by
    apply (Nat.floor_lt hn).mpr
    push_cast
    linarith [div_le_self (by positivity : (0:ℚ) ≤ 2^p)
      (by linarith : 1 ≤ 2*clip u)]
  refine ⟨by omega,?_⟩
  have hi : (threshold p u:ℚ) ≤ 2^p/(2*clip u)+1/2 := Nat.floor_le hn
  have hj : (2:ℚ)^p/(2*clip u)+1/2 < (threshold p u:ℚ)+1 := Nat.lt_floor_add_one _
  have hi' : (threshold p u:ℝ) ≤ 2^p/(2*(clip u:ℝ))+1/2 := by
    simpa using (Rat.cast_le (K:=ℝ)).mpr hi
  have hj' : (2:ℝ)^p/(2*(clip u:ℝ))+1/2 < (threshold p u:ℝ)+1 := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr hj
  rw [fraction,abs_le,pow_succ]
  have : 0 < (clip u:ℝ) := by exact_mod_cast hc'
  constructor <;> field_simp at * <;> linarith

/-- Two guard bits suffice even for the unscaled reciprocal. -/
theorem threshold_error (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (hu : |(u:ℝ)-z| ≤ 1/(2:ℝ)^(p+2)) :
    |fraction p (threshold p u) - 1/(2*z)| ≤ 1/(2:ℝ)^p := by
  have hc := (clipped u).1
  have hz' : 0 < z := by linarith [hz.1]
  have hc' : (0:ℝ) < clip u := by linarith
  have hb : (1/2:ℝ) ≤ 2*(clip u:ℝ)*z := by nlinarith [hz.1]
  have hd : |1/(2*(clip u:ℝ))-1/(2*z)| ≤ 2 * |(clip u:ℝ)-z| := by
    rw [show 1/(2*(clip u:ℝ))-1/(2*z) = (z-(clip u:ℝ))/(2*(clip u:ℝ)*z) by
      field_simp,abs_div,abs_of_pos (by positivity : 0 < 2*(clip u:ℝ)*z),abs_sub_comm]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg ((clip u:ℝ)-z))]
  calc
    _ ≤ _ := abs_sub_le _ (1/(2*(clip u:ℝ))) _
    _ ≤ 1/(2:ℝ)^(p+1) + 2 * (1/(2:ℝ)^(p+2)) := add_le_add (nearest p u).2
      (hd.trans (mul_le_mul_of_nonneg_left ((clip_error u hz).trans hu) (by norm_num)))
    _ = _ := by rw [pow_add,pow_add]; ring

theorem threshold_valid (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (hu : |(u:ℝ)-z| ≤ 1/(2:ℝ)^(p+2)) :
    Valid p (threshold p u) z := by
  have hz' : 0 < z := by linarith [hz.1]
  refine ⟨(nearest p u).1,?_⟩
  rw [show fraction p (threshold p u)*z-1/2 = (fraction p (threshold p u)-1/(2*z))*z by
    field_simp,abs_mul,abs_of_pos hz']
  exact (mul_le_of_le_one_right (abs_nonneg _) hz.2).trans (threshold_error hz hu)

end HexagonV2.Calibration
