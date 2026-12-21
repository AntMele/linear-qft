import UnitaryQFT.Subword.Estimate

/-! Appendix G. An exponential moment for a single word.
We use sin²(πx) as a potential for the distance of x to the nearest
integer. The conditional estimate from Appendix I gives a direct
exponential bound without invoking a martingale tail theorem. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Subword
open scoped Real

/-- The parameter a is half the angle in radians. A sign changes
the phase angle by π, and hence the half-angle by π/2. -/
def offset (a : ℝ) (b : Bool) : ℝ := -a + if b then π/2 else 0

def charge (a : ℝ) (b : Bool) : ℝ := 2*a^2 + if b then 1 else 0

private theorem exp_linear {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    Real.exp (x/16) ≤ 1 + x/15 := by
  apply (Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ x/16) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

theorem drift (z a : ℝ) (b : Bool) :
    Real.cos (z-offset a b)^2 * Real.sin z^2 +
    Real.sin (z-offset a b)^2 * Real.cos z^2 ≤
    3/4 * Real.sin (2*z)^2 + charge a b := by
  cases b with
  | false => simpa [offset,charge] using conditional_bound z (-a)
  | true =>
    have h₁ : Real.sin z^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq z]
    have h₂ : Real.cos z^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq z]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (Real.cos (z-offset a true)))
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Real.sin (z-offset a true)))
    simp only [charge,ite_true]
    nlinarith [Real.sin_sq_add_cos_sq (z-offset a true),sq_nonneg (Real.sin (2*z))]

theorem exponential_drift (z a : ℝ) (b : Bool) :
    Real.cos (z-offset a b)^2 * Real.exp (Real.sin z^2/16) +
    Real.sin (z-offset a b)^2 * Real.exp (Real.cos z^2/16) ≤
    Real.exp (Real.sin (2*z)^2/20 + charge a b/15) := by
  have h₁ := exp_linear (sq_nonneg (Real.sin z)) (by nlinarith [Real.sin_sq_add_cos_sq z])
  have h₂ := exp_linear (sq_nonneg (Real.cos z)) (by nlinarith [Real.sin_sq_add_cos_sq z])
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [drift z a b,Real.cos_sq_add_sin_sq (z-offset a b)]

def heat (n x : ℕ) := Real.sin (theta n x)^2
def accumulated (n x : ℕ) := ∑ j ∈ range n, heat (j+1) x
def potential (n x : ℕ) := accumulated n x / 80 + heat n x / 20

variable (a : ℕ → ℝ) (e : ℕ → Bool)

def prob (n x : ℕ) :=
  ∏ j ∈ range n, Real.cos (theta (j+1) x - offset (a j) (e j))^2

theorem prob_nonneg (n x : ℕ) : 0 ≤ prob a e n x := prod_nonneg fun _ _ => sq_nonneg _

theorem prob_period (n x : ℕ) : prob a e n (x+2^n) = prob a e n x := by
  refine prod_congr rfl fun j hj => ?_
  rw [theta_period _ (mem_range.mp hj)]

theorem heat_period (n x : ℕ) : accumulated n (x+2^n) = accumulated n x := by
  refine sum_congr rfl fun j hj => ?_
  rw [heat,heat,theta_period _ (mem_range.mp hj)]

theorem split_prob (n x : ℕ) (hx : x < 2^n) :
    prob a e (n+1) x = prob a e n x * Real.cos (theta (n+1) x - offset (a n) (e n))^2 ∧
    prob a e (n+1) (x+2^n) = prob a e n x * Real.sin (theta (n+1) x - offset (a n) (e n))^2 := by
  have h (y : ℕ) : prob a e (n+1) y =
      prob a e n y * Real.cos (theta (n+1) y - offset (a n) (e n))^2 := prod_range_succ _ _
  rw [h,h,prob_period,theta_next hx,add_sub_right_comm,Real.cos_add_pi_div_two,neg_sq]
  exact ⟨rfl,rfl⟩

theorem normalized (n : ℕ) : ∑ x ∈ range (2^n), prob a e n x = 1 := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    rw [pow_succ,Nat.mul_two,sum_range_add,← sum_add_distrib,← ih]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := split_prob a e n x (mem_range.mp hx)
    rw [Nat.add_comm (2^n),h₁,h₂,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem moment_step (n x : ℕ) (hx : x < 2^n) :
    prob a e (n+1) x * Real.exp (potential (n+1) x) +
    prob a e (n+1) (x+2^n) * Real.exp (potential (n+1) (x+2^n)) ≤
      prob a e n x * Real.exp (potential n x) * Real.exp (charge (a n) (e n) / 15) := by
  have h (y : ℕ) : potential (n+1) y = accumulated n y / 80 + heat (n+1) y / 16 := by
    rw [potential,accumulated,sum_range_succ,accumulated]
    ring
  obtain ⟨h₁,h₂⟩ := split_prob a e n x hx
  rw [h₁,h₂,h,h,heat_period,potential,heat,heat,heat,theta_next hx,
    Real.sin_add_pi_div_two,theta_double hx,Real.exp_add,Real.exp_add,Real.exp_add]
  have hc := mul_le_mul_of_nonneg_left (exponential_drift (theta (n+1) x) (a n) (e n))
    (mul_nonneg (prob_nonneg a e n x) (Real.exp_pos (accumulated n x / 80)).le)
  rw [Real.exp_add] at hc
  exact le_trans (le_of_eq (by ring)) (hc.trans_eq (by ring))

theorem moment (n : ℕ) :
    ∑ x ∈ range (2^n), prob a e n x * Real.exp (potential n x) ≤
      Real.exp (∑ j ∈ range n, charge (a j) (e j) / 15) := by
  induction n with
  | zero => simp [prob,potential,heat,theta,accumulated]
  | succ n ih =>
    rw [pow_succ,Nat.mul_two,sum_range_add,← sum_add_distrib,sum_range_succ,Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [Nat.add_comm (2^n)]
    exact moment_step a e n x (mem_range.mp hx)

end UnitaryQFT.Product.Mask
