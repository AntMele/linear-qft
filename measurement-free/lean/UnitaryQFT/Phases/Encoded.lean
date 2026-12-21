import UnitaryQFT.Phases.Weights

/-!
# Implementing the projection by encoding the shift

The shift is applied through the transpose of E. Consequently a character
with frequency d on Z acquires frequency E d on the extra shift. We first
prove an exact identity for the truncated product, then put the discarded
terms back and bound their contribution.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] {s t k : ℕ}

def encShift (s : ℕ) (E : Matrix K J ℤ) (a : Args I J) (z : K → Word k) : Args I J :=
  {a with Z := a.Z + (2:ℤ)^(s-k) • (Eᵀ *ᵥ reps z)}

def encoded (s t j : ℕ) (E : Matrix K J ℤ) (S : Finset J) (a : Args I J)
    (B : (K → Word (j+1)) → ℂ) : Functional (Args I J) where
  toFun F := test (j+1) t (E *ᵥ plane j S) (fun z => F (encShift s E a z) * B z)
  map_add' F G := by
    simp only [Pi.add_apply, add_mul]
    exact map_add (test (j+1) t (E *ᵥ plane j S))
      (fun z => F (encShift s E a z) * B z) (fun z => G (encShift s E a z) * B z)
  map_smul' c F := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact map_smul (test (j+1) t (E *ᵥ plane j S)) c (fun z => F (encShift s E a z) * B z)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem encShift_mode (hk : k ≤ s) (E : Matrix K J ℤ) (a : Args I J)
    (u v : I → ℤ) (c d : J → ℤ) (z : K → Word k) :
    mode s u v c d (encShift s E a z) =
    mode s u v c d a * ∏ i, χ (((E *ᵥ d) i : Word k) * z i) := by
  simp only [mode, encShift, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [← add_assoc, Int.cast_add, χ_add, transpose_dot, scale_int hk]
  simp only [dotProduct, reps, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, χ_sum]

def lowAux (t : ℕ) (g : K → Word k → ℂ) (z : K → Word k) : ℂ :=
  truncated 1 t (fun i => g i (z i))

def fullAux (g : K → Word k → ℂ) (z : K → Word k) : ℂ := ∏ i, g i (z i)

omit [DecidableEq I] in
theorem encoded_mode (j : ℕ) (hj : j < s) {E : Matrix K J ℤ}
    (h : BinaryDistance E (2*t)) (S : Finset J) (a : Args I J)
    (g : K → Word (j+1) → ℂ) (hg : ∀ i, g i 0 = 1)
    (u v : I → ℤ) (c d : J → ℤ) :
    encoded s t j E S a (lowAux t g) (mode s u v c d) =
      projectAt s j S a (mode s u v c d) := by
  let q := plane j S
  let T := test (j+1) t (E *ᵥ q)
  let N := (univ : Finset K).powerset.filter (fun R => R.card ≤ t)
  let b (R : Finset K) (i : K) (z : Word (j+1)) := if i ∈ R then g i z - 1 else 1
  let M := mode s u v c d
  let term (R : Finset K) (z : K → Word (j+1)) :=
    ∏ i, χ (((E *ᵥ d) i : Word (j+1)) * z i) * b R i (z i)
  have he : (fun z => M (encShift s E a z) * lowAux t g z) =
      M a • ∑ R ∈ N, term R := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp only [M, encShift_mode hj, lowAux, truncated, piece, term, b, N,
      prod_mul_distrib, mul_assoc, mul_sum]
  have hw (R : Finset K) (hR : R ∈ N) :
      T (term R) = projection d j S * piece 1 R (fun _ => 1) := by
    have hh := weighted_sparse h d q (b R) R (mem_filter.mp hR).2
      (fun i hi z => by simp [b, hi])
    simpa only [piece, b, hg, q, plane_iff, projection_eq] using hh
  change T (fun z => M (encShift s E a z) * lowAux t g z) = _
  rw [he, map_smul, map_sum, project_mode j hj]
  rw [sum_congr rfl hw, ← mul_sum]
  change M a * (projection d j S * truncated 1 t (fun _ : K => 1)) = _
  rw [truncated_ones, mul_one]

/-- Linearity upgrades the identity to the full product of residual factors. -/
theorem encoded_low (j : ℕ) (hj : j < s) {E : Matrix K J ℤ}
    (h : BinaryDistance E (2*t)) (S : Finset J) (a : Args I J)
    (g : K → Word (j+1) → ℂ) (hg : ∀ i, g i 0 = 1) (f : Pair s → ℂ) :
    encoded s t j E S a (lowAux t g) (residual f) = projectAt s j S a (residual f) := by
  rw [residual, factors_expansion, map_sum, map_sum]
  apply sum_congr rfl
  intro α _
  rw [map_smul, map_smul, jointMode, encoded_mode j hj h S a g hg]

omit [DecidableEq I] [DecidableEq J] in
theorem residual_bound (f : Pair s → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (a : Args I J) :
    ‖residual f a‖ ≤ 1 := by
  rw [residual, factors, norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hf _)

/-- Finite form of the auxiliary error Δ in Appendix J. -/
theorem encoded_error (j : ℕ) (hj : j < s) {E : Matrix K J ℤ}
    (h : BinaryDistance E (2*t)) (S : Finset J) (a : Args I J)
    (g : K → Word (j+1) → ℂ) (hg : ∀ i, g i 0 = 1) (f : Pair s → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (hδ : ∀ i z, ‖g i z - 1‖ ≤ δ) :
    ‖encoded s t j E S a (fullAux g) (residual f) - projectAt s j S a (residual f)‖ ≤
      6^Fintype.card K * δ^(t+1) := by
  rw [← encoded_low j hj h S a g hg]
  let T := test (j+1) t (E *ᵥ plane j S)
  let F (z : K → Word (j+1)) := residual f (encShift s E a z)
  change ‖T (fun z => F z * fullAux g z) - T (fun z => F z * lowAux t g z)‖ ≤ _
  rw [← map_sub, show (6:ℝ) = 3*2 by norm_num, mul_pow, mul_assoc]
  apply test_bound _ _ _ (by positivity)
  intro z
  rw [Pi.sub_apply, ← mul_sub, norm_mul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (residual_bound f hf _))
    (tail_bound (by simp : ‖(1:ℂ)‖ ≤ 1) h₀ h₁ t (fun i => g i (z i)) (fun _ => hδ _ _))

end UnitaryQFT.Batch
