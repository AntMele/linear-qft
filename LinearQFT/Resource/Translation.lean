import LinearQFT.Resource.PhaseError

/-!
Parseval for the finite differences of the residual phase. The uniform
expectation in the input coordinates and the expectation over the two
error labels are taken with different measures.
-/

noncomputable section
namespace LinearQFT.Resource
open Matrix Finset
open scoped ComplexConjugate

variable {p : ℕ}

theorem osc_add (l : Label p) (z h : Pair p) : osc l (z+h) = osc l z * osc l h := by
  rw [osc, osc, osc, ← χ_add]
  simp only [Prod.fst_add, Prod.snd_add]
  congr 1
  ring

theorem residual_expansion (p w : ℕ) :
    kernel p *ᵥ coeff (raw p w) = invM p • residual p w := by
  funext z
  apply mul_left_cancel₀ (a := twist z) (by intro h; simpa [h] using norm_twist z)
  have he := congrFun (expansion (raw p w)) z
  rw [frame_split, ← mulVec_mulVec, diag_vec] at he
  rw [he, Pi.smul_apply, smul_eq_mul]
  rcases z with ⟨x,y⟩
  rw [raw_factor, choi_apply]
  unfold twist
  simp only
  ring

theorem coeff_formula (w : ℕ) (u v : Word p) :
    coeff (raw p w) (u,v) = invM p ^ 2 *
      ∑ z : Pair p, residual p w z * χ (v*z.1 - u*z.2) := by
  have he := congrArg (fun x => (kernel p)ᴴ *ᵥ x) (residual_expansion p w)
  dsimp only at he
  rw [mulVec_mulVec, kernel_gram, one_mulVec] at he
  rw [he, mulVec, dotProduct, mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [conjTranspose_apply, kernel, of_apply, Complex.star_def, map_mul, conj_invM,
    osc, ← χ_neg, neg_sub, Pi.smul_apply, smul_eq_mul]
  ring

theorem translated (w : ℕ) (h : Pair p) :
    kernel p *ᵥ (fun l => osc l h * coeff (raw p w) l) =
      fun z => invM p * residual p w (z+h) := by
  funext z
  have he := congrFun (residual_expansion p w) (z+h)
  rw [Pi.smul_apply, smul_eq_mul] at he
  rw [← he, mulVec, dotProduct, mulVec, dotProduct]
  apply sum_congr rfl
  intro i _
  simp only [kernel, of_apply, osc_add]
  ring

theorem difference (w : ℕ) (h : Pair p) :
    kernel p *ᵥ (fun l => (osc l h - 1) * coeff (raw p w) l) =
      fun z => invM p * (residual p w (z+h) - residual p w z) := by
  have he := congrArg₂ (· - ·) (translated w h) (residual_expansion p w)
  dsimp only at he
  rw [← mulVec_sub] at he
  simpa only [sub_mul, one_mul, Pi.sub_def, Pi.smul_def, smul_eq_mul, mul_sub] using he

/-- Parseval with the normalization M⁻² on the word-pair side. -/
theorem finite_difference_energy (w : ℕ) (h : Pair p) :
    (∑ l, weights (raw p w) l * ‖osc l h - 1‖^2) =
      (((2:ℝ)^p)⁻¹)^2 * ∑ z, ‖residual p w (z+h) - residual p w z‖^2 := by
  have hi := isIso_gram (kernel p) (kernel_gram p)
  have he := hi (fun l => (osc l h - 1) * coeff (raw p w) l)
  rw [difference] at he
  have hs : _ ^ 2 = _ ^ 2 := congrArg (fun t : ℝ => t^2) he.symm
  simp only [len_sq, norm_mul, norm_invM, mul_pow, ← mul_sum] at hs
  rw [← hs]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem energy_first (p w s : ℕ) :
    (∑ l, weights (raw p w) l * ‖osc l (2^s,0) - 1‖^2) ≤ 2 * alpha w := by
  rw [finite_difference_energy, Fintype.sum_prod_type]
  simp only [Prod.mk_add_mk, add_zero]
  refine (mul_le_mul_of_nonneg_left (mean_shift p w s) (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

theorem energy_second (p w s : ℕ) :
    (∑ l, weights (raw p w) l * ‖osc l (0,2^s) - 1‖^2) ≤ 2 * alpha w := by
  rw [finite_difference_energy, Fintype.sum_prod_type, sum_comm]
  have he : (∑ y : Word p, ∑ x : Word p, ‖residual p w (x,y+2^s) -
      residual p w (x,y)‖^2) ≤ (2:ℝ)^p * (2^p * (2 * alpha w)) := by
    refine le_trans (le_of_eq ?_) (mean_shift p w s)
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [residual_swap w x (y+2^s), residual_swap w x y]
  simp only [Prod.mk_add_mk, add_zero]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

end LinearQFT.Resource
