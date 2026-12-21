import UnitaryQFT.Bootstrap.Fidelity

/-! We only need one comparison of integers per circuit after evaluating its normalized trace. The two bits of slack cover rounding and conversion from average error. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {s w : ℕ} {gs : List (Gate (s+w))}

def tests (s : ℕ) := 3*s+3

def enough (u : Gaussian) (r m : ℕ) :=
  decide (((2:ℤ)^r-u.re)*2^m ≤ 2*2^r)

theorem enough_iff (u : Gaussian) (r m : ℕ) :
    enough u r m = true ↔ 1-(u.val r).re ≤ 2/(2:ℝ)^m := by
  rw [enough,decide_eq_true_eq,Gaussian.val_re,le_div_iff₀ (by positivity),
    ←mul_one (2:ℝ),← mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^r)]
  field_simp
  norm_cast
  rw [mul_comm (2^r) 2]

def passes (s w : ℕ) (gs : List (Gate (s+w))) :=
  let v := Fourier.coefficients (s:=s) (w:=w) (a:=0) gs
  let t := Fourier.guard s (tests s)
  enough (evaluate v.out t) (shift s t (Fourier.exponent s gs.length)) (tests s)

theorem criteria (gs : List (Gate (s+w))) (hs : 3 ≤ s) (he : 2 ∣ s) :
    (Acts gs (line w) (line w) (qft s) (1/2^(tests s)) → passes s w gs = true) ∧
    (passes s w gs = true → Acts gs (line w) (line w) (qft s) (1/2^s)) := by
  let t := tests s
  have ha := Fourier.approximation (s:=s) (w:=w) (a:=0) gs hs he t
  have hv := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re,abs_le] at hv
  change - (1/(2:ℝ)^tests s) ≤ _ - fidelity gs ∧ _ - fidelity gs ≤ 1/(2:ℝ)^tests s at hv
  unfold passes
  rw [enough_iff]
  rw [show 2/(2:ℝ)^tests s = 2*(1/2^tests s) by ring]
  dsimp only [t] at hv
  constructor
  · intro h
    have hh := deficit h
    have hu : 1/(2:ℝ)^tests s ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans_eq (by norm_num)
    have hl := pow_le_of_le_one (by positivity) hu (by decide : (2:ℕ) ≠ 0)
    linarith only [hv.1, hh, hu, hl, show 0 ≤ 1/(2:ℝ)^tests s by positivity]
  · intro h
    apply joint (by positivity)
    have hh : 1-fidelity gs ≤ 3/(2:ℝ)^tests s := by
      rw [show 3/(2:ℝ)^tests s = 3*(1/2^tests s) by ring]
      linarith only [h,hv.2]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(2:ℝ)^s)).trans
    rw [tests,pow_add,pow_mul']
    field_simp
    norm_num

end UnitaryQFT.Preprocessing.Bootstrap
