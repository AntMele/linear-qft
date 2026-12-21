import UnitaryQFT.Recenter.Long
import UnitaryQFT.Inverse.Power

/-! Rounding the one long entry changes the inverse power by at
most 12m/2^P. The same coefficient table is used on both sides
of the comparison. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

noncomputable section

variable {a : Poly s}

def delta (a : Poly s) (d p : ℕ) :=
  Inverse.recentered (2^p) (2^s-1) (U a d p) ((long s p).out.val (2^p))

theorem lipschitz (hs : s ≤ p) :
    (∑ j ∈ range (2^s-1+1), (j:ℝ) / ((2^p:ℕ):ℝ)^(32*(1+j))) ≤ 1 := by
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  push_cast
  let P := (2:ℝ)^p
  have hp : (1:ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^s ≤ P := pow_le_pow_right₀ (by norm_num) hs
  calc
    _ ≤ ∑ _ ∈ range (2^s), P/P^2 := by
      refine sum_le_sum fun i hi => div_le_div₀ (by positivity) ?_ (by positivity)
        (pow_le_pow_right₀ hp (by omega))
      exact (by exact_mod_cast (mem_range.mp hi).le : (i:ℝ) ≤ 2^s).trans he
    _ = (2:ℝ)^s * (P/P^2) := by simp
    _ ≤ P*(P/P^2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = 1 := by field_simp

theorem rounding_error (h : Ready p v a d) (hs : 2 ≤ s) :
    ‖(1-eval a d)-delta a d p‖ ≤ 3/2^(2^p) := by
  have hp : 4 ≤ p := by have := order h; omega
  have hu (j : ℕ) (_hj : j ≤ 2^s-1) : ‖U a d p j‖ ≤ 1 :=
    (normalized h hs j).trans (by norm_num)
  have ht := (t_bound hs p).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num)))
  rw [div_one] at ht
  rw [recenter,delta]
  refine (Inverse.recentered_rounding _ hu ht ((long_small hs hp).trans (by norm_num))
    (2^p)).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (lipschitz (by have := order h; omega))).trans
    (long_error hs p)

theorem power_gap (hp : 4 ≤ p) : p+5 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

theorem endpoints (h : Ready p v a d) (hs : 2 ≤ s) :
    (2:ℝ)^p*‖1-eval a d‖ ≤ 1/2 ∧ (2:ℝ)^p*‖delta a d p‖ ≤ 1/2 := by
  have hp : 4 ≤ p := by have := order h; omega
  have h₀ : (2:ℝ)^p * ‖1-eval a d‖ ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left h.close (by positivity)).trans ?_
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
      show (4:ℝ)=2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (2:ℝ)^p*‖(1-eval a d)-delta a d p‖ ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (rounding_error h hs) (by positivity)).trans ?_
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_assoc]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (power_gap hp))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have he := norm_le_norm_sub_add (delta a d p) (1-eval a d)
  rw [norm_sub_rev] at he
  constructor
  · linarith
  · refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^p)).trans ?_
    linarith

theorem inverse_error (h : Ready p v a d) (hs : 2 ≤ s) (hm : m ≤ 2^p) :
    ‖1/(eval a d)^m - 1/(1-delta a d p)^m‖ ≤ 12*m/2^(2^p) := by
  obtain ⟨hl,hu⟩ := endpoints h hs
  have he {z : ℂ} (hz : (2:ℝ)^p*‖z‖ ≤ 1/2) : ‖z‖ < 1 ∧ m*‖z‖ ≤ 1/2 := by
    have hh := le_mul_of_one_le_left (norm_nonneg z)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=p))
    exact ⟨by linarith,(mul_le_mul_of_nonneg_right (by exact_mod_cast hm :
      (m:ℝ) ≤ 2^p) (norm_nonneg z)).trans hz⟩
  have hi := Inverse.inverse_rounding (he hl).1 (he hu).1 (he hl).2 (he hu).2
  rw [sub_sub_cancel] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left (rounding_error h hs) (by positivity)).trans_eq ?_)
  ring

end
end UnitaryQFT.Preprocessing.Calibration.Recenter
