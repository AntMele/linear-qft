import UnitaryQFT.Fourier.Kernel
import LinearQFT.Resource.Transition

/-!
# The conditional law of the estimate in Appendix I

The parameters t and w are the label and the number of diagonals retained.
The argument e to the weight function is an additive error. We use its
low j bits to compute the angle in the j-bit expectation.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Finset
open scoped Real

def omitted (w t j e : ℕ) : ℝ :=
  π * (((t+e) % 2^(j+1-w):ℕ):ℝ) / 2^(j+1)

def theta (j e : ℕ) : ℝ := π * ((e % 2^j:ℕ):ℝ) / 2^j

def factor (w t j e : ℕ) := Real.cos (theta (j+1) e - omitted w t j e)^2

def weight (w t n e : ℕ) := ∏ j ∈ range n, factor w t j e

def expectation (w t n : ℕ) (f : ℕ → ℝ) :=
  ∑ e ∈ range (2^n), weight w t n e * f e

theorem weight_nonneg (w t n e : ℕ) : 0 ≤ weight w t n e :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem omitted_bound (w t j e : ℕ) : 0 ≤ omitted w t j e ∧ omitted w t j e ≤ π / 2^w := by
  unfold omitted
  refine ⟨by positivity, ?_⟩
  by_cases h : j+1 ≤ w
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.mod_one, Nat.cast_zero, mul_zero, zero_div]
    positivity
  have hc : (((t+e) % 2^(j+1-w):ℕ):ℝ) ≤ 2^(j+1-w) := by
    exact_mod_cast (Nat.mod_lt (t+e) (by positivity : 0 < 2^(j+1-w))).le
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by
    rw [← pow_add, Nat.sub_add_cancel (by omega)])

theorem mod_add_pow (e j n : ℕ) (h : j ≤ n) : (e+2^n) % 2^j = e % 2^j := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ h), add_zero, Nat.mod_mod]

theorem theta_period {j n : ℕ} (e : ℕ) (h : j ≤ n) :
    theta j (e+2^n) = theta j e := by
  rw [theta, theta, mod_add_pow _ _ _ h]

theorem omitted_period {w j n : ℕ} (t e : ℕ) (hw : 0 < w) (h : j ≤ n) :
    omitted w t j (e+2^n) = omitted w t j e := by
  rw [omitted, omitted, ← Nat.add_assoc, mod_add_pow _ _ _ (by omega)]

theorem weight_period {w : ℕ} (t n e : ℕ) (hw : 0 < w) :
    weight w t n (e+2^n) = weight w t n e := by
  refine prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [factor, factor, theta_period _ h, omitted_period _ _ hw h.le]

theorem theta_double {n e : ℕ} (he : e < 2^n) : theta n e = 2 * theta (n+1) e := by
  have he' : e < 2^(n+1) := he.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  rw [theta, theta, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he', pow_succ]
  ring

theorem theta_next {n e : ℕ} (he : e < 2^n) :
    theta (n+1) (e+2^n) = theta (n+1) e + π / 2 := by
  have he' : e + 2^n < 2^(n+1) := by rw [pow_succ]; omega
  rw [theta, theta, Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt (by omega : e < 2^(n+1))]
  push_cast
  rw [pow_succ]
  field_simp

/-- Split the last bit, retaining all dependence on the lower bits. -/
theorem expectation_step {w : ℕ} (hw : 0 < w) (t n : ℕ) (f : ℕ → ℝ) :
    expectation w t (n+1) f =
      expectation w t n (fun e =>
        Real.cos (theta (n+1) e - omitted w t n e)^2 * f e +
        Real.sin (theta (n+1) e - omitted w t n e)^2 * f (e+2^n)) := by
  rw [expectation, pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have step (x : ℕ) : weight w t (n+1) x = weight w t n x * factor w t n x :=
    prod_range_succ _ _
  rw [Nat.add_comm (2^n) e, step, step, weight_period _ _ _ hw, factor, factor,
    theta_next (mem_range.mp he), omitted_period _ _ hw le_rfl,
    show theta (n+1) e + π / 2 - omitted w t n e =
      theta (n+1) e - omitted w t n e + π / 2 by ring, Real.cos_add_pi_div_two]
  ring

theorem expectation_lower {w : ℕ} (hw : 0 < w) (t n : ℕ) (f : ℕ → ℝ)
    (period : ∀ e, f (e+2^n) = f e) :
    expectation w t (n+1) f = expectation w t n f := by
  rw [expectation_step hw]
  congr 1
  funext e
  rw [period, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

theorem normalized {w : ℕ} (hw : 0 < w) (t n : ℕ) :
    expectation w t n (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [expectation, weight]
  | succ n ih => rw [expectation_lower hw _ _ _ (fun _ => rfl), ih]

end UnitaryQFT.Subword
