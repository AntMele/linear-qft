import LinearQFT.Scaling.Quantum

/-!
The uniform parameter in the discussion is log₂(n/ε). Use a positive
integer upper bound on this logarithm, so that the case n = 1 is also
covered without a special circuit.
-/

noncomputable section
namespace LinearQFT.AccuracyBounds
open Factory Blocks Circuit Scaling

variable {l p n Q : ℕ} {ε : ℝ}

def length (x : ℝ) : ℕ := max 1 ⌈Real.logb 2 x⌉₊

theorem length_pos (x : ℝ) : 0 < length x := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem pow_length (x : ℝ) (hx : 0 < x) : x ≤ (2:ℝ)^length x := by
  rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) hx]
  exact Nat.ceil_le.mp (le_max_right _ _)

theorem length_bound {x : ℝ} (hx : 0 < x) (h : x ≤ (2:ℝ)^l) (hl : 0 < l) :
    length x ≤ l := by
  refine max_le hl (Nat.ceil_le.mpr ?_)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx,Real.rpow_natCast]
  exact h

theorem length_log {x : ℝ} (hx : 2 ≤ x) :
    (length x : ℝ) ≤ 2 * Real.logb 2 x := by
  have he : 1 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith),Real.rpow_one]
    exact hx
  have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 x)
  rw [length,Nat.cast_max,Nat.cast_one]
  exact max_le (by linarith) (by linarith)

theorem margin (x : ℝ) (h : x ≤ (2:ℝ)^l) (hl : 0 < l) :
    128*x ≤ (2:ℝ)^(8*l) := by
  rw [show (128:ℝ) = 2^7 by norm_num]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^7)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem width_scale (hn : 0 < n) (hε : 0 < ε) (h : n/ε ≤ (2:ℝ)^l) (hl : 0 < l) :
    Blocks.width n (ε/8) ≤ 8*l := by
  apply min_le_of_right_le
  apply Nat.ceil_le.mpr
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
  refine le_trans ?_ (margin _ h hl)
  rw [div_div_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four]) hε.le

theorem batch_scale (S : Setup) (hp : 0 < p) (hε : 0 < ε) (hl : 0 < l)
    (h : 4*p*((Q:ℝ)+1)/ε ≤ (2:ℝ)^(8*l)) :
    S.batch p Q ε ≤ batchFactor S 0 * l := by
  have ha := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_mul] at ha
  have he : S.need p Q ε ≤ thresholdFactor S 0 * l := by
    unfold Setup.need threshold
    refine max_le ?_ (Nat.ceil_le.mpr ?_)
    · exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ hl)
    have hc : ((0:ℕ)+8:ℝ)*Real.log 2 / S.κ ≤ (thresholdFactor S 0 : ℝ) :=
      Nat.ceil_le.mp (le_max_right _ _)
    rw [Nat.cast_mul]
    refine (div_le_div_of_nonneg_right ha S.decay.le).trans ?_
    convert mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) l) using 1
    push_cast
    ring
  refine (S.upper _ _ _).trans ?_
  rw [batchFactor,add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hl) (Nat.mul_le_mul_left _ he)

theorem batch_log (S : Setup) (hp : 0 < p) (hQ : 0 < Q) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (S.batch p Q ε : ℝ) ≤
      (batchFactor S 0 : ℝ) * (2 * Real.logb 2 (p*((Q:ℝ)+1)/ε)) := by
  let x := p*((Q:ℝ)+1)/ε
  have hx : 2 ≤ x := by
    unfold x
    rw [le_div_iff₀ hε]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hl := length_pos x
  have hm := margin _ (pow_length x (by linarith)) hl
  have hu : 4*p*((Q:ℝ)+1)/ε ≤ (2:ℝ)^(8*length x) := by
    rw [mul_assoc,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 128)
      (by linarith : 0 ≤ x)).trans hm
  have hb := batch_scale S hp hε hl hu
  have hc : (S.batch p Q ε : ℝ) ≤ (batchFactor S 0:ℝ)*length x := by exact_mod_cast hb
  exact hc.trans (mul_le_mul_of_nonneg_left (length_log hx) (by positivity))

end LinearQFT.AccuracyBounds
