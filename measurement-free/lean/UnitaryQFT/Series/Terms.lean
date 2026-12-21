import UnitaryQFT.Series.Average

/-! For each positive degree the fraction accepted, divided by the number of possible degrees, approximates the corresponding real Taylor coefficient. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}

namespace Parts
variable (p : Parts A t)


theorem scale_le (h : p.Enough s m d) (x : A) :
    0 ≤ 8*p.value x ∧ 8*p.value x ≤ 1 := by
  obtain ⟨hl,hu⟩ := p.bound h x
  exact ⟨by positivity,hu.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))⟩

theorem digits_error (h : p.Enough s m d) (hk : k ≤ 2^m) (x : A) :
    |(p.value x)^k * (∑ z : Digits s k, digitWeight k z) * 2^(m+3*k) / 2^m -
      (2*π*p.value x)^k/k.factorial| ≤ 1/(2:ℝ)^(32*s) := by
  have hs : 1 ≤ s := (Nat.one_le_pow m 2 (by decide)).trans h.count
  obtain ⟨ha,hb⟩ := digit_bound hs (hk.trans h.count)
  let r := ∑ z : Digits s k, digitWeight k z
  have hc : |r-(π/4)^k/k.factorial| ≤ 1/(2:ℝ)^(32*s) := by
    refine abs_le.mpr ⟨?_,?_⟩ <;> unfold r <;>
      linarith only [ha,hb,show 0 ≤ 1/(2:ℝ)^(32*s) by positivity]
  obtain ⟨hl,hu⟩ := p.scale_le h x
  have he : |(8*p.value x)^k| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hl hu
  rw [show (2*π*p.value x) = 8*p.value x*(π/4) by ring,mul_pow (8*p.value x),
    pow_add _ m,pow_mul (2:ℝ) 3 k,
    show (p.value x)^k*r*(2^m*((2:ℝ)^3)^k)/2^m = (8*p.value x)^k*r by
      rw [mul_pow];norm_num;field_simp]
  rw [mul_div_assoc,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hc

noncomputable def chance (s m k : ℕ) (x : A) :=
  sampleMean (p.accepts (s:=s) (K:=2^m) x m k) / 2^m

theorem chance_error (h : p.Enough s m d) (hk : k ≤ 2^m) (hk' : 0 < k) (x : A) :
    |p.chance s m k x - (2*π*p.value x)^k/k.factorial| ≤ 2/(2:ℝ)^(32*s) := by
  rw [chance,show (2:ℝ)/(2:ℝ)^(32*s) = 1/2^(32*s)+1/2^(32*s) by ring]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (p.digits_error h hk x))
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (p.expected h hk hk' x)

noncomputable def argument (x : A) := ((2*π*p.value x:ℝ):ℂ)*Complex.I

theorem complex_error (h : p.Enough s m d) (hk : k ≤ 2^m) (hk' : 0 < k) (x : A) :
    ‖(p.chance s m k x:ℂ)*Complex.I^k - (p.argument x)^k/k.factorial‖ ≤ 2/(2:ℝ)^(32*s) := by
  rw [argument,mul_pow,mul_div_right_comm,←sub_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one,
    ←Complex.ofReal_pow,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact p.chance_error h hk hk' x

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
