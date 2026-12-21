import UnitaryQFT.Classical.TableError

/-! Exact coefficients for Clifford+T simulation. A table shares its denominator
`2^d`. Each numerator is a vector of four signed integers in the basis
`1, ζ, ζ², ζ³`, where `ζ = exp(πi/4)`. No complex arithmetic is needed by
the executable operations on these vectors. -/
namespace UnitaryQFT.Preprocessing.Exact
open scoped ComplexConjugate

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Coeff
def zero : Coeff := ⟨0,0,0,0⟩
def one : Coeff := ⟨1,0,0,0⟩
def three : Coeff := ⟨3,0,0,0⟩
def H : Coeff := ⟨0,1,0,-1⟩
def T : Coeff := ⟨0,2,0,0⟩

def add (x y : Coeff) : Coeff := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def neg (x : Coeff) : Coeff := ⟨-x.a, -x.b, -x.c, -x.d⟩
def reflect (x : Coeff) : Coeff := ⟨x.a, -x.d, -x.c, -x.b⟩
def scale (x : Coeff) (n : ℕ) : Coeff := ⟨x.a*2^n, x.b*2^n, x.c*2^n, x.d*2^n⟩

def times (x y : Coeff) : Coeff :=
  ⟨x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b, x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d, x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

/-- Each coordinate needs at most b+1 magnitude bits and one sign bit. -/
def Small (x : Coeff) (b : ℕ) : Prop :=
  |x.a| ≤ 2^b ∧ |x.b| ≤ 2^b ∧ |x.c| ≤ 2^b ∧ |x.d| ≤ 2^b

variable {x y : Coeff} {b c : ℕ}
theorem small_zero : zero.Small 0 := by simp [zero, Small]
theorem small_one : one.Small 0 := by norm_num [one, Small]
theorem small_three : three.Small 2 := by norm_num [three, Small]
theorem small_H : H.Small 1 := by norm_num [H, Small]
theorem small_T : T.Small 1 := by norm_num [T, Small]

theorem Small.mono (hx : x.Small b) (h : b ≤ c) : x.Small c := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have he := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h
  exact ⟨ha.trans he, hb.trans he, hc.trans he, hd.trans he⟩

theorem Small.add (hx : x.Small b) (hy : y.Small b) : (x.add y).Small (b+1) := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨ha',hb',hc',hd'⟩ := hy
  simp only [Small, Coeff.add, pow_succ]
  refine ⟨(abs_add_le ..).trans ?_,(abs_add_le ..).trans ?_,
    (abs_add_le ..).trans ?_,(abs_add_le ..).trans ?_⟩ <;> omega

theorem Small.neg (hx : x.Small b) : x.neg.Small b := by
  simpa [Small, Coeff.neg] using hx

theorem Small.reflect (hx : x.Small b) : x.reflect.Small b := by
  simpa [Small, Coeff.reflect, and_assoc, and_left_comm, and_comm] using hx

theorem Small.scale (hx : x.Small b) (n : ℕ) : (x.scale n).Small (b+n) := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  simp only [Small, Coeff.scale, abs_mul, abs_pow, abs_of_pos (by decide : (0:ℤ)<2), pow_add]
  exact ⟨mul_le_mul_of_nonneg_right ha (by positivity), mul_le_mul_of_nonneg_right hb (by positivity),
    mul_le_mul_of_nonneg_right hc (by positivity), mul_le_mul_of_nonneg_right hd (by positivity)⟩

private theorem abs4 {z₁ z₂ z₃ z₄ : ℤ} {r : ℤ}
    (h₁ : |z₁| ≤ r) (h₂ : |z₂| ≤ r) (h₃ : |z₃| ≤ r) (h₄ : |z₄| ≤ r) :
    |z₁+z₂+z₃+z₄| ≤ r*2^2 := by
  simp only [abs_le] at *
  omega

theorem Small.times (hx : x.Small b) (hy : y.Small c) :
    (x.times y).Small (b+c+2) := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨ha',hb',hc',hd'⟩ := hy
  simp only [Small, Coeff.times, sub_eq_add_neg, pow_add]
  refine ⟨abs4 ?_ ?_ ?_ ?_,abs4 ?_ ?_ ?_ ?_,abs4 ?_ ?_ ?_ ?_,abs4 ?_ ?_ ?_ ?_⟩ <;>
    simp only [abs_neg,abs_mul] <;> apply mul_le_mul <;> first | assumption | positivity

noncomputable section
noncomputable def ζ : ℂ := Complex.exp (Real.pi * Complex.I / 4)

def val (x : Coeff) (d : ℕ) : ℂ :=
  (x.a + x.b*ζ + x.c*ζ^2 + x.d*ζ^3) / 2^d

theorem val_zero (d : ℕ) : zero.val d = 0 := by simp [val,zero]
theorem val_one : one.val 0 = 1 := by simp [val,one]
theorem val_three : three.val 0 = 3 := by norm_num [val,three]
theorem val_T : T.val 1 = Complex.exp (Real.pi * Complex.I / 4) := by
  simp [val,T,ζ]

private theorem ζ_sq : ζ^2 = Complex.I := by
  rw [ζ, sq, ← Complex.exp_add, show (Real.pi : ℂ) * Complex.I / 4 +
    Real.pi * Complex.I / 4 = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

private theorem ζ_four : ζ^4 = -1 := by
  rw [show 4 = 2*2 by rfl, pow_mul, ζ_sq, Complex.I_sq]

private theorem ζ_explicit :
    ζ = (Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2 * Complex.I := by
  rw [ζ, show (Real.pi:ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ):ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  push_cast
  rfl

theorem val_H : H.val 1 = 1 / (Real.sqrt 2 : ℂ) := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hh : ζ - ζ^3 = (Real.sqrt 2 : ℂ) := by
    rw [show ζ^3 = ζ^2*ζ by ring, ζ_sq, ζ_explicit]
    linear_combination -(Real.sqrt 2 : ℂ)/2 * Complex.I_sq
  simp [val,H,←sub_eq_add_neg,hh]
  field_simp
  exact h

theorem val_add (x y : Coeff) (d : ℕ) : (x.add y).val d = x.val d + y.val d := by
  simp [val,add]
  ring

theorem val_neg (x : Coeff) (d : ℕ) : x.neg.val d = -x.val d := by
  simp [val,neg]
  ring

theorem val_times (x y : Coeff) (d e : ℕ) :
    (x.times y).val (d+e) = x.val d * y.val e := by
  simp only [val, times, Int.cast_add, Int.cast_sub, Int.cast_mul,pow_add,div_mul_div_comm]
  congr 1
  linear_combination - (x.b*y.d+x.c*y.c+x.d*y.b+
    (x.c*y.d+x.d*y.c)*ζ+x.d*y.d*ζ^2 : ℂ)*ζ_four

theorem val_scale (x : Coeff) (d n : ℕ) : (x.scale n).val (d+n) = x.val d := by
  simp only [val,scale, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
  field_simp

theorem val_scale_one (x : Coeff) (d : ℕ) : (x.scale 1).val (d+1) = x.val d :=
  val_scale x d 1

theorem val_div (x : Coeff) (d n : ℕ) : x.val (d+n) = x.val d / 2^n := by
  rw [val,val,pow_add,div_div]

theorem val_reflect (x : Coeff) (d : ℕ) : x.reflect.val d = conj (x.val d) := by
  have h1 : conj ζ = -ζ^3 := by
    rw [show ζ^3 = ζ^2*ζ by ring, ζ_sq, ζ_explicit]
    simp [map_ofNat]
    linear_combination (Real.sqrt 2 : ℂ)/2 * Complex.I_sq
  have h2 : conj (ζ^2) = -ζ^2 := by rw [ζ_sq,Complex.conj_I]
  have h3 : conj (ζ^3) = -ζ := by
    simpa using congrArg (fun z => -conj z) h1.symm
  simp only [val,reflect,map_div₀,map_add,map_mul,h2,h3,h1,map_intCast,Int.cast_neg,
    map_pow, map_ofNat]
  ring

end
end Coeff
end UnitaryQFT.Preprocessing.Exact
