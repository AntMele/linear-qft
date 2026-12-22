import UnitaryQFT.Precision.Scaled

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! A nonzero integer norm bounds the probability of failing the test. -/

def D : ℝ := 4-2*t
def D' : ℝ := 4+2*t

theorem D_eval : 1 + (t - 1)^2 = D := by unfold D; linear_combination t_sq
theorem D'_eval : 1 + (-t - 1)^2 = D' := by unfold D'; linear_combination t_sq
theorem D_pos : 0 < D := by rw [← D_eval]; positivity
theorem D'_pos : 0 < D' := by rw [← D'_eval]; positivity
theorem D_norm : D * D' = 8 := by unfold D D'; linear_combination -4 * t_sq

private theorem indep (a b : ℤ) (h : (a : ℝ) + b*t = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b; simp at h; exact ⟨h,rfl⟩
  have hn : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exfalso
  apply irrational_sqrt_two.ne_rational (-a) b
  rw [eq_div_iff hn, Int.cast_neg]
  change t * _ = _
  linarith

private theorem nonsquare (a b : ℤ) (k : ℕ) :
    ((a:ℝ)^2-2*b^2)^2 ≠ 8*((2:ℝ)^k)^2 := by
  intro h
  let l : ℤ := a^2 - 2*b^2
  have ht : (l:ℝ)^2 = 8*((2:ℝ)^k)^2 := by unfold l; push_cast; exact h
  have hu : t = ((|l| : ℤ) : ℝ) / ((2 * 2^k : ℤ) : ℝ) := by
    push_cast
    rw [eq_div_iff (by positivity)]
    calc
      _ = Real.sqrt ((t * (2*2^k))^2) := by
        rw [Real.sqrt_sq_eq_abs,abs_of_pos (by have := t_pos; positivity)]
      _ = _ := by rw [mul_pow,t_sq,mul_pow,← Real.sqrt_sq_eq_abs (l:ℝ),ht]; ring_nf
  exact irrational_sqrt_two.ne_rational _ _ hu

private theorem no_root (a b : ℤ) (k : ℕ) :
    ((a:ℝ)+b*t)^2 ≠ (2:ℝ)^k * D := by
  intro h
  have hh : ((a^2+2*b^2-4*2^k : ℤ) : ℝ) +
      ((2*a*b + 2*2^k : ℤ) : ℝ)*t = 0 := by
    push_cast
    unfold D at h
    linear_combination h - (b:ℝ)^2 * t_sq
  obtain ⟨h₁,h₂⟩ := indep _ _ hh
  have e : (a:ℝ)^2+2*b^2-4*2^k = 0 := by exact_mod_cast h₁
  have f : 2*(a:ℝ)*b+2*2^k = 0 := by exact_mod_cast h₂
  apply nonsquare a b k
  linear_combination ((a:ℝ)^2+2*b^2+4*2^k) * e - 2 * (2*(a:ℝ)*b-2*2^k) * f

private theorem integer_norm {u v : ℝ} {a b : ℤ} {k : ℕ}
    (hu : t^k * u = a + b*t) (hv : (-t)^k * v = a - b*t) :
    ∃ z : ℤ, (z : ℝ) = (4:ℝ)^k * ((D-u^2)*(D'-v^2)) ∧ z ≠ 0 := by
  let x : ℤ := 4*2^k - (a^2+2*b^2)
  let y : ℤ := -2*2^k - 2*a*b
  have h₁ : ((a:ℝ)+b*t)^2 = (2:ℝ)^k * u^2 := by
    rw [←hu,mul_pow,← pow_mul,mul_comm k,pow_mul,t_sq]
  have h₂ : ((a:ℝ)-b*t)^2 = (2:ℝ)^k * v^2 := by
    rw [←hv,mul_pow,← pow_mul,mul_comm k,pow_mul,neg_sq,t_sq]
  have hx : (x:ℝ) + y*t = (2:ℝ)^k * (D-u^2) := by
    unfold x y D; push_cast
    linear_combination -h₁ + (b:ℝ)^2 * t_sq
  have hy : (x:ℝ) - y*t = (2:ℝ)^k * (D'-v^2) := by
    unfold x y D'; push_cast
    linear_combination -h₂ + (b:ℝ)^2 * t_sq
  have hn : ((x^2-2*y^2:ℤ):ℝ) = ((x:ℝ)+y*t)*((x:ℝ)-y*t) := by
    push_cast; linear_combination (y:ℝ)^2 * t_sq
  refine ⟨x^2-2*y^2,?_,?_⟩
  · rw [hn,hx,hy,show (4:ℝ) = 2*2 by norm_num, mul_pow]
    ring
  · intro he
    rw [he, Int.cast_zero, eq_comm, mul_eq_zero] at hn
    have hz : x = 0 ∧ y = 0 := by
      rcases hn with h | h
      · exact indep _ _ h
      · simpa using indep x (-y) (by simpa [sub_eq_add_neg] using h)
    apply no_root a b k
    rw [h₁]
    rw [hz.1,hz.2] at hx
    simp only [Int.cast_zero,zero_mul,add_zero,mul_sub] at hx
    linarith

/-- The probability of the negative eigenspace of X + (√2 − 1)Y. -/
def risk (r : ℝ) := (1-r/Real.sqrt D)/2

theorem norm_gap {k : ℕ} {u v : ℂ} (h : Scaled k u v)
    (hu : u.re^2 ≤ D) (hv : v.re^2 ≤ D') :
    1 ≤ 32*(4:ℝ)^k * risk u.re := by
  obtain ⟨a,b,ha,hb⟩ := h.real
  obtain ⟨z,hz,hne⟩ := integer_norm ha hb
  have hp : (0 : ℝ) ≤ z := by
    rw [hz]; exact mul_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
  have hz0 : 0 ≤ z := by exact_mod_cast hp
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have he : D-u.re^2 = 4*D*(risk u.re * (1-risk u.re)) := by
    have hd := Real.sq_sqrt D_pos.le
    have hd' := Real.sqrt_pos.mpr D_pos
    unfold risk
    field_simp
    linear_combination -4 * u.re^2 * hd
  calc
    1 ≤ (z:ℝ) := hz1
    _ ≤ (4:ℝ)^k * ((D-u.re^2)*D') := by
      rw [hz]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sub_nonneg.mpr hu))
        (by positivity)
    _ = 32 * (4:ℝ)^k * (risk u.re * (1-risk u.re)) := by
      rw [he]; linear_combination (4 * (4:ℝ)^k * (risk u.re * (1-risk u.re))) * D_norm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (risk u.re)]

end UnitaryQFT.Precision
