import UnitaryQFT.Classical.GateList

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! We keep the original expectation and its conjugate together. The
conjugation here changes the sign of √2 and fixes the imaginary unit. -/

abbrev t : ℝ := Real.sqrt 2
abbrev rt : ℂ := (t : ℂ)

theorem t_sq : t^2 = 2 := Real.sq_sqrt (by norm_num)
theorem t_pos : 0 < t := by unfold t; positivity
theorem rt_sq : rt^2 = 2 := by exact_mod_cast t_sq
theorem rt_ne : rt ≠ 0 := Complex.ofReal_ne_zero.mpr t_pos.ne'

def quad (a b c d : ℤ) (x : ℂ) : ℂ :=
  a + b*x + Complex.I * (c + d*x)

/-- After clearing k factors of √2, the two values have the same four
integer coefficients, evaluated at √2 and −√2, respectively. -/
def Scaled (k : ℕ) (u v : ℂ) : Prop :=
  ∃ a b c d : ℤ, rt^k*u = quad a b c d rt ∧ (-rt)^k*v = quad a b c d (-rt)

namespace Scaled
variable {k m : ℕ} {u v w z : ℂ}

theorem int (a : ℤ) : Scaled 0 a a :=
  ⟨a,0,0,0,by simp [quad],by simp [quad]⟩

theorem add (h : Scaled k u v) (j : Scaled k w z) : Scaled k (u+w) (v+z) := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  obtain ⟨e,f,g,l,j₁,j₂⟩ := j
  refine ⟨a+e,b+f,c+g,d+l,?_,?_⟩
  · rw [mul_add,h₁,j₁]; simp only [quad,Int.cast_add]; ring
  · rw [mul_add,h₂,j₂]; simp only [quad,Int.cast_add]; ring

theorem neg (h : Scaled k u v) : Scaled k (-u) (-v) := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  refine ⟨-a,-b,-c,-d,?_,?_⟩
  · rw [mul_neg,h₁]; simp only [quad,Int.cast_neg]; ring
  · rw [mul_neg,h₂]; simp only [quad,Int.cast_neg]; ring

theorem sub (h : Scaled k u v) (j : Scaled k w z) : Scaled k (u-w) (v-z) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem imag (h : Scaled k u v) : Scaled k (Complex.I*u) (Complex.I*v) := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  refine ⟨-c,-d,a,b,?_,?_⟩
  · rw [mul_left_comm,h₁]; simp only [quad,Int.cast_neg]; linear_combination
      ((c : ℂ) + d*rt) * Complex.I_sq
  · rw [mul_left_comm,h₂]; simp only [quad,Int.cast_neg]; linear_combination
      ((c : ℂ) + d*(-rt)) * Complex.I_sq

private theorem scale (a b c d : ℤ) (x : ℂ) (hx : x^2 = 2) :
    x * quad a b c d x = quad (2*b) a (2*d) c x := by
  simp only [quad, Int.cast_mul, Int.cast_ofNat]
  linear_combination ((b : ℂ) + Complex.I*d) * hx

theorem root (h : Scaled k u v) : Scaled k (rt*u) (-rt*v) := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  refine ⟨2*b,a,2*d,c,?_,?_⟩
  · rw [mul_left_comm,h₁,scale _ _ _ _ _ rt_sq]
  · rw [mul_left_comm,h₂,scale _ _ _ _ _ (by rw [neg_sq,rt_sq])]

theorem succ (h : Scaled k u v) : Scaled (k+1) u v := by
  simpa only [Scaled,pow_succ,mul_assoc] using h.root

theorem mono (h : Scaled k u v) (hk : k ≤ m) : Scaled m u v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem divide (h : Scaled k u v) : Scaled (k+1) (u/rt) (v/(-rt)) := by
  simpa only [Scaled,pow_succ,mul_assoc,mul_div_cancel₀ _ rt_ne,
    mul_div_cancel₀ _ (neg_ne_zero.mpr rt_ne)] using h

theorem real (h : Scaled k u v) :
    ∃ a b : ℤ, t^k * u.re = a + b*t ∧ (-t)^k * v.re = a - b*t := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  refine ⟨a,b,?_,?_⟩
  · replace h₁ := congrArg Complex.re h₁
    rw [← Complex.ofReal_pow] at h₁
    simpa [-Complex.ofReal_pow,quad,Complex.mul_re,Complex.mul_im] using h₁
  · replace h₂ := congrArg Complex.re h₂
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow] at h₂
    simpa [-Complex.ofReal_pow,quad,Complex.mul_re,Complex.mul_im,sub_eq_add_neg] using h₂

end Scaled

end UnitaryQFT.Precision
