import UnitaryQFT.Strips.Binomial
import UnitaryQFT.Inverse.Cutoff

/-! Bounds for the short binomial polynomial and its replacement by a dyadic polynomial. -/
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



variable {z w : ℂ}

theorem mass_zero (hj : n < j) : mass k n j = 0 := by
  simp [mass,Nat.choose_eq_zero_of_lt hj]

theorem low_stable (hn : n ≤ 2^k) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (d : ℕ) :
    ‖low k n z d - low k n w d‖ ≤ (d:ℝ)^2*‖z-w‖ := by
  rw [low,low,←sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ range d, (d:ℝ)*‖z-w‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j hj
      rw [term,term,←sub_mul,norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (mass_bound hn _)).trans
        (Inverse.unit_power_difference hz hw j)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _))
    _ = _ := by simp [sq,mul_assoc]

theorem low_saturates (k : ℕ) (z : ℂ) (h : n+1 ≤ d) :
    low k n z d = full k n z := by
  symm
  apply sum_subset (range_mono h)
  intro j _ hj
  rw [term,mass_zero (by simp at hj;omega),mul_zero]

theorem tail (hn : n ≤ 2^k) (hz : ‖z‖ ≤ 1) (d : ℕ) :
    ‖full k n z - low k n z d‖ ≤ ((n:ℝ)+1)*‖z‖^d := by
  rcases le_total (n+1) d with hd|hd
  · rw [low_saturates _ _ hd,sub_self,norm_zero]; positivity
  rw [full,low,low,←sum_sdiff (range_mono hd),add_sub_cancel_right]
  calc
    _ ≤ ∑ _ ∈ range (n+1) \ range d, ‖z‖^d := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j hj
      exact (term_le hn z j).trans (pow_le_pow_of_le_one (norm_nonneg _) hz
        (Nat.le_of_not_gt (fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h))))
    _ ≤ ∑ _ ∈ range (n+1), ‖z‖^d :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
    _ = _ := by simp

theorem error (hn : n ≤ 2^k) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (d : ℕ) :
    ‖full k n z - low k n w d‖ ≤ ((n:ℝ)+1)*‖z‖^d + d^2 * ‖z-w‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (low k n z d) _).trans
    (add_le_add (tail hn hz d) (low_stable hn hz hw d))

/-- Bound after one step of amplitude amplification, applied separately to each row. -/
noncomputable def boost (w : ℂ) := (3*w-w*w*conj w)/2

theorem boost_unit (hz : ‖z‖ = 1) : boost z = z := by
  rw [boost,mul_assoc z,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  push_cast;ring

theorem boost_sub (z w : ℂ) :
    boost z - boost w =
      (3*(z-w)-(z-w)*z*conj z-w*(z-w)*conj z-w*w*conj (z-w))/2 := by
  rw [boost,boost,map_sub];ring

theorem boost_le (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 2) :
    ‖z-boost w‖ ≤ 5*‖z-w‖ := by
  conv_lhs => arg 1; lhs; rw [←boost_unit hz]
  rw [boost_sub,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans
    ((add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl).trans ?_))
  simp only [norm_mul,RCLike.norm_conj,hz,Complex.norm_ofNat,mul_one]
  rw [show 5*‖z-w‖*2 = 3*‖z-w‖+‖z-w‖+2*‖z-w‖+2*2*‖z-w‖ by ring]
  gcongr

end Strips

end UnitaryQFT.Preprocessing.Wired
