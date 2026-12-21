import UnitaryQFT.Product.MaskActive

/-! Appendix G. Exponential concentration of the Fourier label,
with explicit constants uniform in the number and width of the words.
We only need a bound on the total number of signs. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset
open scoped Real Classical

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℕ → ℝ) (e : I → ℕ → Bool) {t : ℝ}

def heavy (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] (t r : ℝ) :=
  univ.filter (fun x : Grid (2^m) I => r < (weight t x : ℝ))

theorem tail_bound (m : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    ∑ x ∈ heavy m I t r, ‖coeff (signal a e) x‖^2 ≤
      Real.exp (budget a e m - r*t^2/20) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),sum_mul]
  apply le_trans _ (coeff_moment a e m)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (heavy m I t r))
    (fun x _ _ => mul_nonneg (sq_nonneg ‖coeff (signal a e) x‖)
      (Real.exp_pos (intensity x / 80)).le))
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp]
  have hr : r < (weight t x : ℝ) := (mem_filter.mp hx).2
  linarith only [weight_le ht x,mul_le_mul_of_nonneg_right hr.le (sq_nonneg t)]

def signCount (m : ℕ) :=
  (univ.filter (fun ij : I × Fin m => e ij.1 ij.2.val = true)).card

omit [DecidableEq I] in
theorem signs_eq (m : ℕ) :
    (signCount e m : ℝ) = ∑ i, ∑ j ∈ range m, if e i j then (1:ℝ) else 0 := by
  have he : (signCount e m : ℝ) =
      ∑ ij : I × Fin m, if e ij.1 ij.2.val then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun j => if e i j then (1:ℝ) else 0) m

omit [DecidableEq I] in
theorem budget_bound {A : ℝ} (ha : ∀ i j, j < m → |a i j| ≤ A) :
    budget a e m ≤ (2 * Fintype.card I * m * A^2 + signCount e m) / 15 := by
  have h : ∑ i, ∑ j ∈ range m, 2*(a i j)^2 ≤ 2 * Fintype.card I * m * A^2 := by
    calc
      _ ≤ ∑ _ : I, ∑ _ ∈ range m, 2*A^2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
        rw [← sq_abs (a i j)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (ha i j (mem_range.mp hj)) 2) (by norm_num)
      _ = _ := by simp [mul_comm,mul_left_comm]
  simp only [budget,charge,← sum_div,sum_add_distrib,signs_eq]
  gcongr

/-- Here m·card I = 2N. Each aᵢⱼ is half of the omitted angle. -/
theorem spectral {N : ℕ} {ρ A α : ℝ} (ht : 0 ≤ t)
    (hN : Fintype.card I * m = 2*N)
    (ha : ∀ i j, j < m → |a i j| ≤ A)
    (he : (signCount e m : ℝ) ≤ α*N) (hsmall : 4*A^2 + α ≤ 3/8 * ρ*t^2) :
    ∑ x ∈ heavy m I t (ρ*N), ‖coeff (signal a e) x‖^2 ≤
      Real.exp (-(ρ*t^2/40)*N) := by
  apply (tail_bound a e m ht _).trans
  rw [Real.exp_le_exp]
  have hh : (Fintype.card I : ℝ)*m = 2*N := by exact_mod_cast hN
  linarith only [budget_bound a e ha, he, congrArg (· * A^2) hh,
    mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)]

/-- Fix the activity threshold and the allowed fraction of active bits
before choosing the constants for the phase approximation and decoder.
The same exponent works at every larger truncation width. -/
theorem spectral_constants {ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (C : ℝ) :
    ∃ (α : ℝ) (w₀ : ℕ), 0 < α ∧ ∀ w ≥ w₀, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m N : ℕ) (a : I → ℕ → ℝ) (e : I → ℕ → Bool),
      Fintype.card I*m = 2*N → (∀ i j, j < m → |a i j| ≤ C/2^w) →
      (signCount e m : ℝ) ≤ α*N →
      ∑ x ∈ heavy m I t (ρ*N), ‖coeff (signal a e) x‖^2 ≤
        Real.exp (-(ρ*t^2/40)*N) := by
  let α := 3/16*ρ*t^2
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨w₀,hw₀⟩ := pow_unbounded_of_one_lt (4*C^2/α) (by norm_num : (1:ℝ)<4)
  refine ⟨α,w₀,hα,?_⟩
  intro w hw I _ _ m N a e hN ha he
  apply spectral a e ht.le hN ha he
  have hb : 4*(C/(2:ℝ)^w)^2 ≤ α := by
    rw [div_pow,← pow_mul,Nat.mul_comm w,pow_mul,← mul_div_assoc]
    norm_num
    rw [div_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hα).mp
      (hw₀.trans_le (pow_le_pow_right₀ (by norm_num) hw))).le.trans_eq (mul_comm _ _)
  unfold α at *
  linarith

end UnitaryQFT.Product.Mask
