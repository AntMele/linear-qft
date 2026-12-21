import UnitaryQFT.Subword.Law

/-!
# Transitions of the estimation error, Lemma I.2

The law depends on the input. All estimates are uniform in that input.
We bound the expectation of the squared sine by induction, then use
the same transition detector as in the adaptive manuscript.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Finset
open scoped Real

private theorem sin_shift (z h : ℝ) :
    Real.sin (z-h)^2 ≤ 3/2 * Real.sin z ^ 2 + 3 * h^2 := by
  let a := Real.sin z * Real.cos h
  let b := Real.cos z * Real.sin h
  have ha : a^2 ≤ Real.sin z ^ 2 := by
    unfold a
    rw [mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq h, mul_nonneg (sq_nonneg (Real.sin z))
      (sq_nonneg (Real.sin h)), congrArg (Real.sin z ^ 2 * ·) (Real.sin_sq_add_cos_sq h)]
  have hb : b^2 ≤ h^2 := by
    unfold b
    rw [mul_pow]
    nlinarith [Real.sin_sq_le_sq (x := h), mul_nonneg (sq_nonneg (Real.sin z))
      (sq_nonneg (Real.sin h)), congrArg (· * Real.sin h ^ 2) (Real.sin_sq_add_cos_sq z)]
  rw [Real.sin_sub]
  change (a-b)^2 ≤ _
  nlinarith [sq_nonneg (a+2*b)]

/-- The two possible values of the next bit give a contraction. -/
theorem conditional_bound (z h : ℝ) :
    Real.cos (z-h)^2 * Real.sin z ^ 2 + Real.sin (z-h)^2 * Real.cos z ^ 2 ≤
      3/4 * Real.sin (2*z)^2 + 2*h^2 := by
  calc
    _ = (Real.sin (2*z-h)^2 + Real.sin h^2) / 2 := by
      conv_rhs =>
        rw [show 2*z-h = z + (z-h) by ring, Real.sin_add,
          show Real.sin h = Real.sin z * Real.cos (z-h) - Real.cos z * Real.sin (z-h) by
            rw [← Real.sin_sub, sub_sub_cancel]]
      ring
    _ ≤ _ := by linarith [sin_shift (2*z) h, Real.sin_sq_le_sq (x := h)]

def energy (w t n : ℕ) := expectation w t n (fun e => Real.sin (theta n e)^2)

theorem energy_step {w : ℕ} (hw : 0 < w) (t n : ℕ) :
    energy w t (n+1) ≤ 3/4 * energy w t n + 2 * (π/2^w)^2 := by
  have hm := normalized hw t n
  unfold energy
  rw [expectation_step hw]
  conv_rhs => rhs; rw [← mul_one (2 * _), ← hm]
  simp only [expectation, Finset.mul_sum, ← sum_add_distrib, mul_one]
  refine sum_le_sum fun e he => ?_
  rw [theta_next (mem_range.mp he), Real.sin_add_pi_div_two, theta_double (mem_range.mp he)]
  have hh := omitted_bound w t n e
  have h := conditional_bound (theta (n+1) e) (omitted w t n e)
  have he' := h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.1 hh.2 2) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left he' (weight_nonneg w t n e)).trans_eq (by ring)

theorem energy_bound {w : ℕ} (hw : 0 < w) (t n : ℕ) :
    energy w t n ≤ 8 * (π/2^w)^2 := by
  induction n with
  | zero =>
    simp [energy, expectation, theta]
    positivity
  | succ n ih => linarith [energy_step hw t n]

theorem energy_marginal {w p j : ℕ} (hw : 0 < w) (t : ℕ) (hj : j ≤ p) :
    expectation w t p (fun e => Real.sin (theta j e)^2) = energy w t j := by
  induction p, hj using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [expectation_lower hw _ _ _ (fun e => by rw [theta_period _ hn]), ih]

theorem detector {p : ℕ} (e : Word p) (j : ℕ) (h : LinearQFT.transition e j = true) :
    1 ≤ 2 * Real.sin (theta (j+1) e.val)^2 := by
  have hc := transition_cos e j h
  rw [show 2 * π * (↑(e.val % 2^(j+1)) / (2:ℝ)^(j+1)) =
      2 * theta (j+1) e.val by unfold theta; ring, Real.cos_two_mul'] at hc
  linarith [Real.sin_sq_add_cos_sq (theta (j+1) e.val)]

/-- Lemma I.2 for the distribution in the fixed-kernel identity. -/
theorem transition_bound {p w j : ℕ} (hw : 0 < w) (t : Word p) (hj : j < p) :
    (∑ e : Word p, if LinearQFT.transition e j then weight w t.val p e.val else 0)
      ≤ 16 * π^2 / 4^w := by
  calc
    _ ≤ 2 * expectation w t.val p (fun e => Real.sin (theta (j+1) e)^2) := by
      rw [sum_word_range, expectation, Finset.mul_sum]
      refine sum_le_sum fun e he => ?_
      split
      next h =>
        have hd := detector (e:Word p) j h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp he)] at hd ⊢
        exact (le_mul_of_one_le_right (weight_nonneg _ _ _ _) hd).trans_eq (by ring)
      · exact mul_nonneg (by norm_num) (mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _))
    _ ≤ 2 * (8 * (π/2^w)^2) := by
      rw [energy_marginal hw _ hj]
      exact mul_le_mul_of_nonneg_left (energy_bound hw _ _) (by norm_num)
    _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm]; ring

end UnitaryQFT.Subword
