import UnitaryQFT.Product.SecondAxisEnergy

/-! A choice of the rate independent of the first-axis budget.
The two quarter budgets cover the two inner correlations. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real

theorem floor_budget {N d : ℕ} (hd : 0 < d) (hN : 2*d ≤ N) :
    1/(2*(d:ℝ))*N ≤ ((N/d:ℕ):ℝ) := by
  have h : N ≤ (N/d)*(2*d) := by
    have hl := Nat.mod_lt N hd
    have hr := Nat.mod_add_div N d
    rw [show (N/d)*(2*d) = 2*(d*(N/d)) by ring]
    omega
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem exponential_constants {c : ℝ} (hc : 0 < c) :
    ∃ v : ℕ, 0 < v ∧ ∀ {N : ℕ}, v ≤ N →
       3*Real.exp (-(c/2)*N) ≤ 1/(2:ℝ)^(N/v) := by
  obtain ⟨v,hv⟩ := exists_nat_gt (6/c)
  have hv' : 0 < (v:ℝ) := lt_trans (by positivity) hv
  have hvc : 6 ≤ (v:ℝ)*c := ((div_lt_iff₀ hc).mp hv).le
  refine ⟨v,by exact_mod_cast hv',?_⟩
  intro N hN
  have hn : (v:ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : ((N/v:ℕ):ℝ)*v ≤ N := by exact_mod_cast Nat.div_mul_le_self N v
  have ha := mul_le_mul_of_nonneg_right hn hc.le
  have hb := mul_le_mul_of_nonneg_right hdiv hc.le
  have hh : 2 + -(c/2)*N + ((N/v:ℕ):ℝ) ≤ 0 := by
    nlinarith only [ha,hb,hvc,mul_le_mul_of_nonneg_left hvc (Nat.cast_nonneg (α:=ℝ) (N/v))]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp 2*Real.exp (-(c/2)*N)*(Real.exp 1)^(N/v) := by
      have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have h₃ : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
      gcongr
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul,mul_one,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
      exact hh

theorem angle_constants {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ w₀ : ℕ, ∀ {w : ℕ}, w₀ ≤ w →
      4*(2*(π/2^w))^2 ≤ 3/8*(ρ/2/2)*(t/2/2)^2 := by
  let γ := 3/8*(ρ/2/2)*(t/2/2)^2
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨w₀,hw₀⟩ := pow_unbounded_of_one_lt (4*(2*π)^2/γ) (by norm_num : (1:ℝ)<4)
  refine ⟨w₀,?_⟩
  intro w hw
  rw [← mul_div_assoc,div_pow,← pow_mul,Nat.mul_comm w,pow_mul,← mul_div_assoc]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hγ).mp
    (hw₀.trans_le (pow_le_pow_right₀ (by norm_num) hw))).le.trans_eq (mul_comm _ _)

theorem count_budget {c : ℝ} {M N : ℕ} (h : (M:ℝ) ≤ Real.exp (c/4*N)) :
    (M:ℝ)^2 * (3*Real.exp (-c*N)) ≤ 3*Real.exp (-(c/2)*N) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
    (by positivity : 0 ≤ 3*Real.exp (-c*N))).trans_eq ?_
  rw [sq,mul_left_comm _ (3:ℝ),← Real.exp_add,← Real.exp_add]
  ring_nf

end UnitaryQFT.Product.SecondAxis
