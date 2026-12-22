import HexagonV2.Overlap.Window

/-!
# Frequency tail of a single offset

The geometric sum is small in both tails of the cyclic frequency domain.
We count all M frequencies in the upper bound.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

variable {W : ℕ}

def loss (M W : ℕ) [NeZero M] : ℝ :=
  ∑ k : ZMod M, if (W:ℤ) ≤ |signed k| then ‖transformed M W k ()‖^2 else 0

def retained (M W : ℕ) [NeZero M] : ℝ :=
  ∑ k : ZMod M, if |signed k| < (W:ℤ) then ‖transformed M W k ()‖^2 else 0

theorem retained_loss (hp : 0 < W) (hw : W ≤ M) :
    retained M W + loss M W = 1 := by
  rw [retained,loss,← sum_add_distrib,← normalized hp hw]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_or_ge |signed k| (W:ℤ) with h|h
  · simp [h,not_le_of_gt h]
  · simp [h,not_lt_of_ge h]

theorem retained_mem (hp : 0 < W) (hw : W ≤ M) :
    retained M W ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 ≤ loss M W := sum_nonneg (fun _ _ => by split <;> positivity)
  exact ⟨sum_nonneg (fun _ _ => by split <;> positivity),by linarith [retained_loss hp hw]⟩

theorem geom_tail (hp : 0 < W) (k : ZMod M) (h : (W:ℤ) ≤ |signed k|) :
    ‖geom W k‖ ≤ (M:ℝ)/(2*W) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hw : 0 < (W:ℝ) := by exact_mod_cast hp
  rw [signed_abs] at h
  have h₁ : (W:ℝ) ≤ k.val := by exact_mod_cast (show W ≤ k.val by omega)
  have h₂ : (W:ℝ) + k.val ≤ M := by exact_mod_cast (show W + k.val ≤ M by omega)
  let z := turn ((k.val:ℝ) / M)
  have hc : 4 * ((W:ℝ)/M) ≤ ‖z-1‖ := by
    have hu := chord_lower ((k.val:ℝ) / M) ((W:ℝ)/M) (by positivity)
      (div_le_div_of_nonneg_right h₁ hm.le)
      (by rw [le_sub_iff_add_le,← add_div,div_le_one hm]; exact h₂)
    have ht (x : ℝ) : ‖turn (-x)-1‖ = ‖turn x-1‖ := by
      rw [turn,mul_neg,phase_neg,← map_one (starRingEnd ℂ),← map_sub, RCLike.norm_conj]
      simp [turn]
    rwa [ht] at hu
  have hs : ‖geom W k‖ * (4*((W:ℝ)/M)) ≤ 2 := by
    calc
      _ ≤ ‖geom W k‖ * ‖z-1‖ := by gcongr
      _ = ‖z^W-1‖ := by
        change ‖∑ j ∈ range W, z^j‖ * _ = _
        rw [← norm_mul,geom_sum_mul]
      _ ≤ ‖z^W‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [z]; norm_num
  rw [le_div_iff₀ (by positivity)]
  field_simp at hs
  linarith

theorem loss_bound (hp : 0 < W) (hw : W ≤ M) :
    loss M W ≤ (M:ℝ)^2/(4*W^3) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _ : ZMod M, ((M:ℝ)/(2*W))^2 / (M*W) := by
      refine sum_le_sum fun k _ => ?_
      split
      · rename_i h
        rw [probability hw]
        gcongr
        exact geom_tail hp k h
      · positivity
    _ = _ := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      field_simp
      ring

end HexagonV2.Overlap
