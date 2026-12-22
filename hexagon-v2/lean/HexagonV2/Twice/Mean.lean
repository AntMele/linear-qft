import HexagonV2.Twice.Control

/-!
# Two estimates for the second check

Taking a uniform coherent average preserves a pointwise error bound.
Squaring the modulus of an overlap increases it by at most a factor
of two.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

def avg (p : A → ℝ) : ℝ := (Fintype.card A : ℝ)⁻¹ * ∑ x, p x

omit [DecidableEq A] in
theorem avg_constant [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [avg,hn]

omit [DecidableEq A] in
theorem avg_mono {p q : A → ℝ} (h : ∀ a, p a ≤ q a) : avg p ≤ avg q :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity)

omit [DecidableEq A] in
theorem avg_mem [Nonempty A] {p : A → ℝ} {a b : ℝ} (h : ∀ x, p x ∈ Set.Icc a b) :
    avg p ∈ Set.Icc a b := by
  have h₁ := avg_mono (fun x => (h x).1)
  have h₂ := avg_mono (fun x => (h x).2)
  rw [avg_constant] at h₁ h₂
  exact ⟨h₁,h₂⟩

omit [DecidableEq A] in
theorem mean_bound [Nonempty A] {p : A → ℝ} {c : A → ℂ}
    (h : ∀ x, ‖c x - ↑(p x)‖ ≤ η) :
    ‖((Fintype.card A:ℂ)⁻¹ * ∑ x, c x) - ↑(avg p)‖ ≤ η := by
  have hn : 0 < (Fintype.card A:ℝ) := by positivity
  unfold avg
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← mul_sub,← sum_sub_distrib,norm_mul,norm_inv,Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hn]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => h x)).trans_eq (by simp))

theorem square_bound {a : ℂ} {b : ℝ} (ha : ‖a‖^2 ≤ 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : ‖a-↑b‖ ≤ η) : |‖a‖^2-b^2| ≤ 2*η := by
  have he := (abs_norm_sub_norm_le a (b:ℂ)).trans h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1] at he
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith [hb.1,norm_nonneg a] : 0 ≤ ‖a‖ + b)]
  exact mul_le_mul (by nlinarith [hb.2,norm_nonneg a]) he (abs_nonneg _) (by norm_num)

end HexagonV2.Twice
