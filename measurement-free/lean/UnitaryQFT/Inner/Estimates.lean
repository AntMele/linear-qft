import UnitaryQFT.Inner.Scalar

/-! The adjoint evaluated at zero cancels the phase of a common multiplier. One real threshold suffices to adjust its magnitude. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {f g x y z u v : ℂ} {a b : ℝ} {k n : ℕ}

theorem close_prod (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hu : ‖x-u‖ ≤ a) (hy : ‖y-v‖ ≤ b) :
    ‖x*y-u*v‖ ≤ a+b := by
  calc
    _ = ‖(x-u)*v + x*(y-v)‖ := by ring_nf
    _ ≤ ‖x-u‖*‖v‖ + ‖x‖*‖y-v‖ := by simpa only [norm_mul] using norm_add_le ((x-u)*v) (x*(y-v))
    _ ≤ ‖x-u‖*1 + 1*‖y-v‖ := by gcongr
    _ ≤ _ := by simpa only [mul_one,one_mul] using add_le_add hu hy

theorem close_conj (h : ‖x-y‖ ≤ a) : ‖conj x-conj y‖ ≤ a := by
  rwa [←map_sub,RCLike.norm_conj]

theorem real_choice (hz : 18/25 ≤ ‖z‖) (h : ‖z‖ ≤ 1) (n : ℕ) :
    ∃ k < 2^n, |Compiler.Sign.estimate n k| ≤ 1 ∧
      ‖(Compiler.Sign.estimate n k:ℂ)*(z*conj z)-1/2‖ ≤ 2/(2:ℝ)^n := by
  let t := 1/(2*‖z‖^2)
  have ht : 1 < 2*‖z‖^2 := by nlinarith
  obtain ⟨k,hk,hv,he⟩ := scalar_exists (by unfold t; positivity : 0 ≤ t)
    ((div_lt_one (by linarith)).mpr ht) n
  refine ⟨_,hk,hv,?_⟩
  have hh : t*‖z‖^2 = 1/2 := by
    have := (by linarith : 0 < ‖z‖)
    unfold t
    field_simp
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,
    ←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_one,←Complex.ofReal_div,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←hh,←sub_mul,abs_mul]
  simpa only [abs_of_nonneg (sq_nonneg ‖z‖),mul_one] using
    (mul_le_mul he (by nlinarith [norm_nonneg z] : ‖z‖^2 ≤ 1) (sq_nonneg _) (by positivity))

noncomputable def poly (z : ℂ) := 3*z-4*(z*conj z*z)

theorem poly_close (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) (he : ‖x-u/2‖ ≤ a) :
    ‖poly x-u‖ ≤ 15*a := by
  have hh : ‖u/2‖ ≤ 1 := by rw [norm_div,hu,Complex.norm_ofNat];norm_num
  have hc : ‖conj (u/2)‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have hi : ‖x*conj x‖ ≤ 1 := by rw [norm_mul,RCLike.norm_conj]; nlinarith [norm_nonneg x]
  have hd := close_prod hi hh (close_prod hx hc he (close_conj he)) he
  have h₀ : poly (u/2) = u := by
    have h₁ : u*conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
    unfold poly
    rw [map_div₀,map_ofNat,div_mul_div_comm,h₁]
    ring
  calc
    _ = ‖3*(x-u/2) - 4*(x*conj x*x- (u/2)*conj (u/2)*(u/2))‖ := by
      conv_lhs => arg 1; rhs; rw [← h₀]
      unfold poly
      ring_nf
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul (4:ℂ),Complex.norm_ofNat,Complex.norm_ofNat]
      linarith only [he,hd]

end Inner

end UnitaryQFT.Preprocessing.Wired
