import UnitaryQFT.Recenter.Expansion

/-! The intermediate rows also fit in the precision used for the
final table. Bounding the rows directly avoids differentiating A. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

variable {a : Poly s} {z : Gaussian}

theorem order (h : Ready p v a d) : s*10 ≤ p := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact h.degree

theorem single (h : Ready p v a d) (i : Word s) :
    ‖(a i:ℂ)/2^d‖ ≤ 2^p := by
  rw [norm_div,Complex.norm_intCast,norm_pow,Complex.norm_ofNat]
  refine le_trans ?_ h.weight
  unfold mass
  exact div_le_div_of_nonneg_right
    (single_le_sum (f:=fun i => |(a i:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)) (by positivity)

theorem row_bound (h : Ready p v a d) (hz : ‖z.val k‖ ≤ 1) (i n j : ℕ) :
    ‖coeff a z k d i n j‖ ≤ 2^p * (n:ℝ)^(j+1) := by
  induction n generalizing i j with
  | zero => rw [tail _ _ _ _ _ _ _ (Nat.zero_le _),norm_zero]; positivity
  | succ n ih =>
    have step₁ (j : ℕ) :
        ‖coeff a z k d (i+1) n j*z.val k‖ ≤ 2^p*(n:ℝ)^(j+1) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (by positivity) hz).trans (ih _ _)
    cases j with
    | zero =>
      rw [constant]
      refine (norm_add_le ..).trans ((add_le_add (step₁ _) (single h i)).trans ?_)
      push_cast
      ring_nf
      exact le_rfl
    | succ j =>
      rw [next]
      refine (norm_add_le ..).trans ((add_le_add (step₁ _) (ih _ _)).trans ?_)
      rw [Nat.cast_add_one,←mul_add,pow_succ _ (j+1),←mul_add_one,
        pow_succ _ (j+1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) (by positivity)

theorem row_bits (h : Ready p v a d) (hz : ‖z.val k‖ ≤ 1) (i : ℕ)
    (hn : n ≤ 2^s) (j : ℕ) (hj : j < n) :
    (rows a z k i n j).Fits (d+k*n+(p+s*n)) := by
  apply Gaussian.fits_of_norm
  refine (row_bound h hz i n j).trans ?_
  rw [pow_add _ p,pow_mul]
  have hn' : (n:ℝ) ≤ 2^s := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hn' _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj)) (by positivity)

theorem origin (a : Poly s) (z : Gaussian) (k d : ℕ) :
    coeff a z k d 0 (2^s) 0 = polyAt a d (z.val k) := by
  have he := center a z k d 0
  rw [add_zero,value,sum_eq_single 0] at he
  · simpa using he
  · intro j _ hj
    rw [zero_pow hj,mul_zero]
  · simp

end UnitaryQFT.Preprocessing.Calibration.Recenter
