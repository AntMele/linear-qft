import UnitaryQFT.Calibration.Multiply
import UnitaryQFT.Calibration.Evaluate

/-! Bounds on intermediate words for the circuit-to-polynomial pass.
The short registers hold the convolutions. The larger registers
are used only in the single Horner pass and the three divisions. -/
namespace UnitaryQFT.Preprocessing.Calibration.Fourier
open LinearQFT LinearQFT.Circuit Exact Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {s n w a d g C p : ℕ}
open Small

theorem beta_size (gs : List (Gate (s+w+a))) :
    size (coefficients gs).out ≤ 2^(exponent s gs.length + s + 2) := by
  rw [coefficients_out]
  refine (collect_l1 (stable gs)).trans ?_
  rw [show (4:ℤ)=2^2 by decide, ←pow_add]
  exact pow_le_pow_right₀ (by decide) (by unfold exponent; omega)

theorem beta_width (gs : List (Gate (s+w+a))) (t m : ℕ) :
    (evaluate (coefficients gs).out t).Fits (longWidth s (exponent s gs.length) t m) := by
  have hw := long_le s (exponent s gs.length) t m
  have he := pass_width (b:=longWidth s (exponent s gs.length) t m)
    (beta_size gs) (Root.contract s t) 0 (2^s) le_rfl (by omega)
  rw [pass_eq] at he
  exact he

theorem cube_width (a : Poly s) {d m h : ℕ} (ha : size a ≤ 2^(d+h))
    (u : Cuts) (hu : u.Valid m) :
    let z := product (u.poly s m) a
    let r := product z (reflect z)
    let L := m+d+h
    size z ≤ 2^L ∧ size r ≤ 2^(L+L) ∧
    ∀ (i : Word s) (S : Finset (Word s)),
      |∑ j ∈ S, u.poly s m j * a (i-j)| ≤ 2^L ∧
      |∑ j ∈ S, z j * reflect z (i-j)| ≤ 2^(L+L) ∧
      |∑ j ∈ S, r j * z (i-j)| ≤ 2^(L+L+L) ∧
      |3*2^(m+d+(m+d))*z i| + |(-4)*product r z i| ≤ 2^(L+L+L+3) := by
  intro z r L
  have hp : size (u.poly s m) * size a ≤ 2^L := by
    unfold L
    rw [add_assoc,pow_add]
    exact mul_le_mul (hu.size s) ha (size_nonneg _) (by positivity)
  have hz : size z ≤ 2^L := (product_size ..).trans hp
  have hr : size z * size (reflect z) ≤ 2^(L+L) := by
    rw [reflect_size,pow_add]
    exact mul_le_mul hz hz (size_nonneg _) (by positivity)
  have hr' : size r ≤ 2^(L+L) := (product_size ..).trans hr
  have hc : size r * size z ≤ 2^(L+L+L) := by
    rw [pow_add]
    exact mul_le_mul hr' hz (size_nonneg _) (by positivity)
  refine ⟨hz,hr',fun i S => ⟨(convolve_partial ..).trans hp,(convolve_partial ..).trans hr,
    (convolve_partial ..).trans hc,?_⟩⟩
  have hh : 2^(m+d+(m+d)) * |z i| ≤ (2:ℤ)^(L+L+L) := by
    rw [pow_add _ (L+L) L]
    exact mul_le_mul (pow_le_pow_right₀ (by decide) (by unfold L; omega))
      ((entry_bound ..).trans hz) (abs_nonneg _) (by positivity)
  have ht := (entry_bound (product r z) i).trans ((product_size ..).trans hc)
  rw [abs_mul,abs_mul (-4:ℤ),abs_of_nonneg (by positivity : 0 ≤ (3:ℤ)*2^(m+d+(m+d))),
    show |(-4:ℤ)| = 4 by decide,pow_add _ (L+L+L) 3]
  linarith [abs_nonneg (product r z i)]

theorem cube_register (s d t m : ℕ) :
    let L := m+d+(s+2)
    L+L+L+3+2 ≤ registers (unitWidth s d t m) := by
  intro L
  unfold L registers unitWidth
  omega

end UnitaryQFT.Preprocessing.Calibration.Fourier
