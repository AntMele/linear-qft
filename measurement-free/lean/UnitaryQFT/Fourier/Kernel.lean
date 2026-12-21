import UnitaryQFT.Fourier.Overlap

/-!
# The distribution of a word displacement

We use d in [0,M) rather than the signed representative of a displacement.
For nonzero d the distance to zero in the cyclic group is min(d,M-d).
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped Real ComplexConjugate

variable {q : ℕ}

theorem sum_word_range {G : Type} [AddCommMonoid G] (f : Word q → G) :
    (∑ i, f i) = ∑ n ∈ range (2^q), f (n : Word q) := by
  refine sum_bij' (fun i _ => i.val) (fun n _ => n)
    (fun i _ => mem_range.mpr (ZMod.val_lt i)) (fun _ _ => mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i) ?_ (fun i _ => by rw [ZMod.natCast_zmod_val])
  exact fun n hn => (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hn))

theorem turn_pow (x : ℝ) (n : ℕ) : turn (n*x) = turn x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, turn_add, ih, pow_succ]

def kernel (M : ℕ) (x : ℝ) : ℂ :=
  (∑ h ∈ range M, turn (x/M) ^ h) / (M:ℂ)

/-- Matrix entries depend only on the displacement d and the control z. -/
theorem transition (u : Word q) (d z : ℕ) :
    wordCoupling q z (u+d) u = kernel (2^q) ((z:ℝ) / 2^(q/2) - d) := by
  rw [wordCoupling, Matrix.mul_assoc, Matrix.mul_apply, sum_word_range, kernel, sum_div]
  refine sum_congr rfl fun h hh => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Matrix.diagonal_mul, qft_apply,
    qft_apply, map_mul, conj_sc, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hh)]
  have he : χ (u*(h : Word q)) * conj (χ ((u+(d:Word q))*(h:Word q))) =
      turn (-((d:ℝ)*h / 2^q)) := by
    rw [← χ_sub, show u * (h:Word q) - (u+(d:Word q))*h = -((d:Word q)*h) by ring, χ_neg,
        ← Nat.cast_mul, χ_nat, Nat.cast_mul, turn, turn, mul_neg, phase_neg]
  rw [show sc q * conj (χ ((u+(d:Word q))*(h:Word q))) *
          (turn ((h:ℝ)*z / (2^q * 2^(q/2))) * (sc q * χ (u*(h:Word q)))) =
          (χ (u*(h:Word q)) * conj (χ ((u+(d:Word q))*(h:Word q)))) * turn ((h:ℝ)*z / (2^q * 2^(q/2))) *
            (sc q * sc q) by ring, he, sc_mul, ← turn_add, ← turn_pow]
  push_cast
  rw [div_eq_mul_inv (turn _)]
  congr 2
  ring

/-- A lower bound on the chord length, valid on both halves of a turn. -/
theorem chord_lower (x t : ℝ) (ht : 0 ≤ t) (hx : t ≤ x) (hx' : t ≤ 1 - x) :
    4 * t ≤ ‖turn (-x) - 1‖ := by
  have hs : 2 * t ≤ Real.sin (π*x) := by
    by_cases h : x ≤ 1/2
    · have h' := Real.mul_le_sin (x := π*x) (mul_nonneg Real.pi_pos.le (by linarith))
        (by nlinarith [Real.pi_pos])
      rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h'
      linarith
    have h' := Real.mul_le_sin (x := π*(1-x)) (mul_nonneg Real.pi_pos.le (by linarith))
      (by nlinarith [Real.pi_pos])
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne', mul_sub π, mul_one π, Real.sin_pi_sub] at h'
    linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [turn, mul_neg, phase_sub_sq, Real.cos_neg, mul_assoc, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (π*x)]

theorem kernel_le_one (M : ℕ) (x : ℝ) : ‖kernel M x‖ ≤ 1 := by
  rw [kernel, norm_div, Complex.norm_natCast]
  rcases M.eq_zero_or_pos with h|h
  · simp [h]
  rw [div_le_iff₀ (by positivity)]
  simpa using norm_sum_le (range M) (fun i => turn (x/(M:ℝ)) ^ i)

/-- The geometric sum gives the reciprocal tail for the kernel. -/
theorem kernel_le {M d : ℕ} (hd : 0 < d) (hd' : d < M)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ‖kernel M (c-d)‖ ≤ 1 / (min d (M-d) : ℕ) := by
  let j := min d (M-d)
  have hj : 0 < j := lt_min hd (by omega)
  have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  by_cases h : d = 1
  · have h1 : min d (M-d) = 1 := by omega
    rw [h1, Nat.cast_one, div_one]
    exact kernel_le_one _ _
  have hx : (j:ℝ)/2 ≤ d-c := by
    have a : (j:ℝ) ≤ d := by exact_mod_cast min_le_left _ _
    have b : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    linarith
  have hy : (j:ℝ)/2 ≤ M-(d-c) := by
    have a : (j:ℝ) ≤ (M:ℝ)-d := by
      rw [← Nat.cast_sub hd'.le]
      exact_mod_cast min_le_right _ _
    linarith
  let z := turn ((c-d)/M)
  have H : 2 * j / M ≤ ‖z-1‖ := by
    unfold z
    rw [show (c-(d:ℝ))/M = -(((d:ℝ)-c)/M) by ring,
      show 2 * (j:ℝ) / M = 4 * ((j:ℝ)/2 / M) by ring]
    refine chord_lower _ _ (by positivity) (div_le_div_of_nonneg_right hx hM.le) ?_
    rw [show 1 - ((d:ℝ)-c) / M = ((M:ℝ)-(d-c))/M by rw [sub_div (M:ℝ), div_self hM.ne']]
    exact div_le_div_of_nonneg_right hy hM.le
  let S := ∑ i ∈ range M, z^i
  have hS : ‖S‖ * (2 * j / M) ≤ 2 := by
    calc
      _ ≤ ‖S‖ * ‖z-1‖ := by gcongr
      _ = ‖z^M-1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖z^M‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [z]; norm_num
  rw [kernel, norm_div, Complex.norm_natCast]
  change ‖S‖ / M ≤ 1 / (j:ℝ)
  rw [div_le_div_iff₀ hM (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ hM] at hS
  nlinarith

end UnitaryQFT
