import UnitaryQFT.Calibration.Polynomial
import UnitaryQFT.Phases.Product

/-! The mean in Appendix D is the zero Fourier coefficient used in
the signed average. The constructed integer vector represents this
coefficient exactly, including the two modified axes. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate
variable {s d b : ℕ} {A : Data s}

theorem collect_l1 (h : Stable A d) :
    ∑ e, |collect A e| ≤ 4 * (2:ℤ)^(d+2*s) := by
  have ha (x y : Word s) (j : Fin 4) :
      ∑ e, |atom A x y j e| ≤ 2^d := by
    simpa [atom,apply_ite abs] using coord_small (h x y).small j
  calc
    _ ≤ ∑ e, ∑ x, ∑ y, ∑ j, |atom A x y j e| :=
      sum_le_sum fun e _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..))
    _ = ∑ x, ∑ y, ∑ j, ∑ e, |atom A x y j e| := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _x : Word s, ∑ _y : Word s, ∑ _j : Fin 4, (2:ℤ)^d :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun j _ => ha x y j
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,card_word,Fintype.card_fin,Nat.cast_pow,
        Nat.cast_ofNat,pow_add,mul_comm 2 s,pow_mul]
      ring

theorem collect_mass (h : Stable A d) (r : ℕ) :
    mass (collect A) (d+r) ≤ (4*(2:ℝ)^(2*s)) / 2^r := by
  rw [mass,pow_add,←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_assoc,←pow_add,add_comm (2*s)]
  exact_mod_cast collect_l1 h

theorem mean_mass (h : Stable A d) :
    mass (collect A) (d+2*s) ≤ 4 := by
  refine (collect_mass h _).trans_eq ?_
  field_simp

noncomputable def residual (A : Data s) (d : ℕ) (u : Batch.Pair s) :=
  value A d u.1 u.2 * conj (χ (u.1*u.2))

theorem local_eq (A : Data s) (d : ℕ) (u : Batch.Pair s) :
    Batch.localGate (residual A d) u = value A d u.1 u.2 := by
  rw [Batch.localGate,residual,mul_left_comm,←χ_sub,sub_self,χ_zero,mul_one]

theorem residual_norm (h : Stable A d) (u : Batch.Pair s) : ‖residual A d u‖ ≤ 1 := by
  rw [residual,norm_mul,RCLike.norm_conj,norm_χ,mul_one]
  exact (h u.1 u.2).1

theorem residual_error (A : Data s) (d : ℕ) (u : Batch.Pair s) :
    ‖residual A d u - 1‖ = ‖value A d u.1 u.2 - χ (u.1*u.2)‖ := by
  rw [←local_eq,Batch.localGate,←mul_sub_one,norm_mul,norm_χ,one_mul]

theorem mean_eq (hs : 3 ≤ s) (A : Data s) (d : ℕ) :
    eval (collect A) (d+2*s) = Batch.coefficient (residual A d) 0 := by
  rw [collect_eval hs,Batch.coefficient_zero,sumPhase,mul_comm 2 s,pow_mul]
  rfl

theorem mean_bound (hs : 3 ≤ s) {δ : ℝ} (he : ∀ x y, ‖value A d x y - χ (x*y)‖ ≤ δ) :
    ‖1-eval (collect A) (d+2*s)‖ ≤ δ := by
  rw [mean_eq hs,Batch.coefficient_zero,norm_sub_rev,div_sub_one (by simp)]
  have hh : (∑ x, ∑ y, residual A d (x,y)) - ((2:ℂ)^s)^2 =
      ∑ x, ∑ y, (residual A d (x,y)-1) := by
    simp [sum_sub_distrib,sq]
  rw [hh,norm_div,norm_pow,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _x : Word s, ∑ _y : Word s, δ :=
      (norm_sum_le ..).trans (sum_le_sum fun x _ =>
        (norm_sum_le ..).trans (sum_le_sum fun y _ => (residual_error A d (x,y)).trans_le (he x y)))
    _ = _ := by simp [sq]; ring

end UnitaryQFT.Preprocessing.Calibration
