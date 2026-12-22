import UnitaryQFT.Strips.Coefficients

/-! Both the implemented base polynomial and the corrected phase are contractions. Replacing the exact root changes the phase only by the computed precision error. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Exact.Run Calibration.Recenter Fast
variable {u : Gaussian}

variable {z w : ℂ}

theorem limited (hn : n ≤ 2^k) (hz : ‖z‖ ≤ 1/2) (d : ℕ) :
    ‖low k n z d‖ ≤ 2 := by
  have he (r : ℕ) : ∑ i ∈ range r, ((1:ℝ)/2)^i = 2-2*((1:ℝ)/2)^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih,pow_succ];ring
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (s:=range d) (fun j _ => (term_le hn z j).trans
    (pow_le_pow_left₀ (norm_nonneg _) hz j))).trans ?_
  rw [he];exact sub_le_self _ (by positivity)

theorem contract (hz : ‖z‖ ≤ 2) : ‖boost z‖ ≤ 1 := by
  rw [boost,show 3*z-z*z*conj z = z*(3-z*conj z) by ring,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_div,norm_mul,Complex.norm_ofNat,
    ←Complex.ofReal_ofNat,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul,←abs_of_nonneg (norm_nonneg z),
    ←abs_mul]
  simp only [abs_norm]
  have h := norm_nonneg z
  exact abs_le.mpr ⟨by linarith [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (‖z‖+1))],
    by linarith [mul_nonneg (by linarith : 0 ≤ ‖z‖+2) (sq_nonneg (‖z‖-1))]⟩

noncomputable def quick (p k h b d n : ℕ) := boost (low k n (base p k h b/2^b) d)
noncomputable def target (p k h b n : ℕ) := boost (full k n (value p k h b))

variable (q : Ready p k h b d)
include q

theorem short_bound : ‖base p k h b/2^b‖ ≤ 1/16 := by
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (base_small q)

theorem value_bound : ‖value p k h b‖ ≤ 1/2 := by
  have ht : ‖adjustment p k h/2^delay p k‖ ≤ 1/4 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (adjustment_small q)
  exact (norm_add_le ..).trans ((add_le_add (short_bound q) ht).trans (by norm_num))

theorem quick_norm (hn : n ≤ 2^k) : ‖quick p k h b d n‖ ≤ 1 :=
  contract (limited hn ((short_bound q).trans (by norm_num)) _)

theorem target_norm (hn : n ≤ 2^k) : ‖target p k h b n‖ ≤ 1 :=
  contract (limited hn (value_bound q) _)

theorem target_error (hn : n ≤ 2^k) :
    ‖target p k h b n - χ (n:Word (k+h))‖ ≤ 60*((2:ℝ)^p)^2/2^(2^p) := by
  have hs : ‖step k h‖ ≤ 1 := (step_bound _ (by have := q.small;omega)).trans
    ((div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      have := q.small
      exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))))
  have hb : (↑(n+1:ℕ):ℝ) ≤ 2 * 2^p := by
    have := hn.trans (Nat.pow_le_pow_right (by decide) q.grid)
    have h₀ : 0 < 2^p := by positivity
    exact_mod_cast (show n+1 ≤ 2*2^p by omega)
  rw [norm_sub_rev,←phase_eq,target]
  refine (boost_le (by rw [phase_eq,norm_χ]) (limited hn (value_bound q) _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (low_stable hn hs ((value_bound q).trans
    (by norm_num)) (n+1)) (by norm_num : (0:ℝ) ≤ 5)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2)
    (value_error q) (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
  ring

end Strips

end UnitaryQFT.Preprocessing.Wired
