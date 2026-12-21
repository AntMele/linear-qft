import UnitaryQFT.Product.ResidualMask

/-! The second argument in Appendix G. Convolution with a factor
of Fourier mass at most one preserves an ℓ² estimate on the
other factor up to the mass of the discarded frequencies. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open Finset
open scoped ComplexConjugate
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {J : Type} [Fintype J]

local notation "G" => Grid M I

theorem weighted (x w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≤ 1) :
    (∑ i, x i * w i)^2 ≤ ∑ i, (x i)^2*w i := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => x i * Real.sqrt (w i))
    (fun i => Real.sqrt (w i))
  have hs (i : J) : x i * Real.sqrt (w i) * Real.sqrt (w i) = x i * w i := by
    rw [mul_assoc,Real.mul_self_sqrt (hw i)]
  simp only [hs,mul_pow,Real.sq_sqrt (hw _)] at hc
  exact hc.trans (mul_le_of_le_one_right
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i)) h)

def energy (S : Finset G) (f : G → ℂ) :=
  ∑ u ∈ univ \ S, ‖coeff f u‖^2

theorem conv (f g : G → ℂ) (u : G) (hg : ∑ v, ‖coeff g v‖ ≤ 1) :
    ‖coeff (fun x => f x * conj (g x)) u‖^2 ≤
      ∑ v, ‖coeff f (u+v)‖^2 * ‖coeff g v‖ := by
  rw [product_coeff]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact weighted _ _ (fun _ => norm_nonneg _) hg

theorem energy_product {S T V : Finset G} (h : ∀ u ∈ S, ∀ v ∈ T, u-v ∈ V)
    {f g : G → ℂ} (hf : ∑ u, ‖coeff f u‖^2 ≤ 1) (hg : ∑ u, ‖coeff g u‖ ≤ 1) :
    energy V (fun x => f x * conj (g x)) ≤ energy S f + tail T g := by
  unfold energy tail
  refine (sum_le_sum fun u _ => conv f g u hg).trans ?_
  rw [sum_comm]
  let a := fun v => ∑ u ∈ univ \ V, ‖coeff f (u+v)‖^2 * ‖coeff g v‖
  change (∑ v, a v) ≤ _
  rw [← sum_add_sum_compl T a]
  apply add_le_add
  · have hb := sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun v _ _ => norm_nonneg (coeff g v))
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (hb.trans hg))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    unfold a
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (shifted_sum S V v (fun u => ‖coeff f u‖^2) (fun _ => sq_nonneg _) (fun u hu => h u hu v hv)) (norm_nonneg _)
  · rw [compl_eq_univ_sdiff]
    refine sum_le_sum fun v _ => ?_
    unfold a
    rw [← sum_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    refine le_trans ?_ hf
    have := shifted_sum ∅ V v (fun u => ‖coeff f u‖^2) (fun _ => sq_nonneg _) (by simp)
    simpa using this

theorem energy_total {f g : G → ℂ} (hf : ∑ u, ‖coeff f u‖^2 ≤ 1)
    (hg : ∑ u, ‖coeff g u‖ ≤ 1) :
    ∑ u, ‖coeff (fun x => f x * conj (g x)) u‖^2 ≤ 1 := by
  have hh := energy_product (S:=∅) (T:=univ) (V:=∅) (by simp) hf hg
  simp [energy,tail] at hh
  exact hh.trans hf

theorem energy_two {S T V : Finset G} (h₁ : ∀ u ∈ S, ∀ v ∈ S, u-v ∈ T)
    (h₂ : ∀ u ∈ T, ∀ v ∈ S, u-v ∈ V) {f g h : G → ℂ}
    (hf : ∑ u, ‖coeff f u‖^2 ≤ 1) (hg : ∑ u, ‖coeff g u‖ ≤ 1)
    (hh : ∑ u, ‖coeff h u‖ ≤ 1) :
    energy V (fun x => f x * conj (g x) * conj (h x)) ≤
      energy S f + tail S g + tail S h :=
  (energy_product h₂ (energy_total hf hg) hh).trans
    (add_le_add_right (energy_product h₁ hf hg) _)

end UnitaryQFT.Product.Residual
