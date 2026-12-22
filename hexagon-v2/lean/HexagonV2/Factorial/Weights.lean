import HexagonV2.Factorial.Trial

/-!
# A uniform bound after reweighting each list

Multiplying each degree-`J` term by `2^(2*p*J)` leaves a geometric
majorant of ratio at most one half. Empty groups contribute exactly one.
This keeps the bound independent of the number of empty groups.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

def coef (p j J : ℕ) : ℂ := keys p j * series p j J

private theorem ratio_le (hj : j ≤ 2^p) (i : Fin j) :
    ‖(i.val:ℂ)/2^(5*p)‖ ≤ 1 / 2^(4*p) := by
  rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show 5*p = p + 4*p by omega, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le.trans hj) (by positivity)

private def bound (p j : ℕ) : ℝ := j * (1 / 2^(4*p) : ℝ)

private theorem bound_nonneg (p j : ℕ) : 0 ≤ bound p j := by unfold bound; positivity

private theorem weighted_bound (hp : 1 ≤ p) (hj : j ≤ 2^p) :
    2^(2*p) * bound p j ≤ (1:ℝ)/2 := by
  have hj' : (j:ℝ) ≤ 2^p := by exact_mod_cast hj
  rw [bound, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ 2^(2*p) * (2:ℝ)^p * 2 := by gcongr
    _ = (2:ℝ)^(2*p+p+1) := by rw [pow_succ, pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem bound_lt (hp : 1 ≤ p) (hj : j ≤ 2^p) : bound p j < 1 := by
  calc
    _ ≤ 2^(2*p) * bound p j :=
      le_mul_of_one_le_left (bound_nonneg p j) (one_le_pow₀ (by norm_num))
    _ ≤ 1/2 := weighted_bound hp hj
    _ < 1 := by norm_num

theorem series_bound (hj : j ≤ 2^p) (J : ℕ) :
    ‖series p j J‖ ≤ ((j:ℝ) * (1 / 2^(4*p)))^J := by
  rw [series_eq hj]
  exact weak_bound (by positivity) (ratio_le hj) J

/-- Summing the accepted order and comparison tests gives exactly `1 / j!`. -/
theorem coef_hasSum (hp : 1 ≤ p) (hj : j ≤ 2^p) :
    HasSum (coef p j) (1 / (↑j.factorial : ℂ)) := by
  have hw := weak_hasSum (by positivity) (ratio_le hj) (bound_lt hp hj)
  have he := factorial (hj.trans (Nat.pow_le_pow_right (by decide)
    (show p ≤ 5*p by omega)))
  rw [← he]
  unfold coef
  simp only [keys, series_eq hj]
  exact hw.mul_left _

private theorem majorant (hp : 1 ≤ p) (hj : j ≤ 2^p) :
    (1 - 2^(2*p) * bound p j)⁻¹ ≤ (2:ℝ)^j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp [bound]
  · have hb := weighted_bound hp hj
    calc
      _ ≤ ((1:ℝ)/2)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
      _ ≤ _ := le_self_pow₀ (by norm_num) hj'.ne'

/-- The factor on the right charges only occupied groups. -/
theorem coef_weighted (hp : 1 ≤ p) (hj : j ≤ 2^p) (n : ℕ) :
    (∑ l : Fin n, (2:ℝ)^(2*p*l.val) * ‖coef p j l.val‖) ≤ 2^j := by
  let r := 2^(2*p) * bound p j
  have hr : 0 ≤ r := mul_nonneg (by positivity) (bound_nonneg p j)
  have hr' : r < 1 := (weighted_bound hp hj).trans_lt (by norm_num)
  calc
    _ ≤ ∑ l : Fin n, r^l.val := by
      refine sum_le_sum fun l _ => ?_
      rw [show r = 2^(2*p) * bound p j from rfl, mul_pow, pow_mul,
        coef, keys, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (keyProb_le _ _)).trans (series_bound hj _))
        (by positivity)
    _ ≤ ∑' l : ℕ, r^l := by
      rw [Fin.sum_univ_eq_sum_range (fun l => r^l)]
      exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun _ _ => by positivity)
    _ = (1-r)⁻¹ := tsum_geometric_of_lt_one hr hr'
    _ ≤ 2^j := majorant hp hj

end HexagonV2.Factorial
