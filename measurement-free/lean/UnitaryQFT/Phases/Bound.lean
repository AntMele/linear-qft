import UnitaryQFT.Phases.Error
import LinearQFT.Quantum.Standard
import LinearQFT.Quantum.Registers

/-!
# Operator norm of the normalized signed average

This concerns the analytic diagonal matrix of the residual construction,
including the mean over the random skew matrix. Realizing this matrix by
an efficient circuit and constructing the two encoders are separate tasks.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT
open scoped Matrix.Norms.L2Operator

variable {I J K Ω : Type} {s t : ℕ}

/-- A finite parameter condition for error at most 2^(-k). Here l bounds
the logarithm of s. Both powers absorb the factor of two for adding the errors. -/
theorem budget_exponential {m n N l B k : ℕ} (hs : s ≤ 2^l)
    (haux : l + m + 3*n + k + 1 ≤ 16*B*(t+1))
    (hmain : l + m + 1 + N + (t+1) + k + 1 ≤ 16*B*(t+1)) :
    budget s t m n N (1 / (2:ℝ)^(16*B)) ≤ 1 / 2^k := by
  have hs' : (s:ℝ) ≤ 2^l := by exact_mod_cast hs
  have hsum : 1 + s * (2:ℝ)^m ≤ 2^(l+m+1) := by
    have hu : (1:ℝ) ≤ 2^(l+m) := one_le_pow₀ (by norm_num)
    have hv : s * (2:ℝ)^m ≤ 2^(l+m) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right hs' (by positivity)
    rw [pow_succ]
    linarith
  have hsplit : 1 / (2:ℝ)^k = 1 / 2^(k+1) + 1 / 2^(k+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hsplit, budget]
  apply add_le_add
  · have h6 : (6:ℝ)^n ≤ 2^(3*n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ (2:ℝ)^l * 2^m * (2^(3*n) * (1 / 2^(16*B))^(t+1)) := by gcongr
      _ ≤ _ := by
        rw [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _ ≤ (2:ℝ)^(l+m+1) * (2^N * (2 * (1 / 2^(16*B)))^(t+1)) := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, mul_one, div_pow, ← pow_mul, ← mul_div_assoc, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype Ω] [Nonempty Ω]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev Input (I : Type) (s : ℕ) := (I → Word s) × (I → Word s)

def ideal (x : Input I s) := χ (x.1 ⬝ᵥ x.2)

/-- The diagonal entry after averaging over the independent choices of
the skew matrix, removing the ideal phase and the factor 3/4. -/
def averaged (t : ℕ) (G H : Matrix J I ℤ) (M : Ω → Matrix J J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (f : Pair s → ℂ) (x : Input I s) : ℂ :=
  (∑ ω, implemented t G H (M ω - (M ω)ᵀ) E rows (reps x.1) (reps x.2) f
    (residual f)) / Fintype.card Ω

theorem averaged_error {G H : Matrix J I ℤ} (M : Ω → Matrix J J ℤ) {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (f : Pair s → ℂ) (x : Input I s)
    (hG : BinaryDistance (encoder G H) t) (hE : BinaryDistance E (2*t))
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : 2*δ ≤ 1) (hδ : ∀ b, ‖f b - 1‖ ≤ δ) :
    ‖averaged t G H M E rows f x - coefficient f 0 ^ Fintype.card (I ⊕ J)‖ ≤
      budget s t (Fintype.card J) (Fintype.card K) (Fintype.card (I ⊕ J)) δ := by
  let val (ω : Ω) := implemented t G H (M ω - (M ω)ᵀ) E rows (reps x.1) (reps x.2) f
    (residual f)
  let c := coefficient f 0 ^ Fintype.card (I ⊕ J)
  have he : averaged t G H M E rows f x - c = (∑ ω, (val ω - c)) / Fintype.card Ω := by
    rw [sum_sub_distrib, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
    · rfl
    · exact_mod_cast Fintype.card_pos.ne'
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm]
  simpa only [card_univ] using norm_sum_bound univ (fun ω => val ω - c) (fun ω _ =>
    implemented_error (M ω - (M ω)ᵀ) rows (reps x.1) (reps x.2) f hG hE hrows hzero hf h₀ h₁ hδ)

/-- The diagonal matrix specified by the signed averaging formula. -/
def normalized (t : ℕ) (G H : Matrix J I ℤ) (M : Ω → Matrix J J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (f : Pair s → ℂ) : Sq (Input I s) :=
  diagonal (fun x => (3/4:ℂ) * averaged t G H M E rows f x * ideal x)

/-- Operator-norm estimate for the analytical batch in the simultaneous
product phases lemma, with explicit finite conditions on the error exponent. -/
theorem batch_bound {G H : Matrix J I ℤ} (M : Ω → Matrix J J ℤ) {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (f : Pair s → ℂ)
    (hG : BinaryDistance (encoder G H) t) (hE : BinaryDistance E (2*t))
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    {l B k : ℕ} (hB : 0 < B) (hδ : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*B))
    (hs : s ≤ 2^l)
    (haux : l + Fintype.card J + 3*Fintype.card K + k + 1 ≤ 16*B*(t+1))
    (hmain : l + Fintype.card J + 1 + Fintype.card (I ⊕ J) + (t+1) + k + 1 ≤ 16*B*(t+1)) :
    ‖normalized t G H M E rows f -
      diagonal (fun x : Input I s =>
        (3/4:ℂ) * (coefficient f 0 ^ Fintype.card (I ⊕ J)) * ideal x)‖ ≤ 1 / 2^k := by
  have hsmall : 2 * (1 / (2:ℝ)^(16*B)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ 16*B)
  have hp : 0 ≤ 1 / (2:ℝ)^k := by positivity
  apply (operator_error_iff _ _ hp).mp
  apply diagonal_near hp
  intro x
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, ideal, norm_χ, mul_one]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
  · norm_num
  · exact (averaged_error M rows f x hG hE hrows hzero hf
      (by positivity) hsmall hδ).trans (budget_exponential hs haux hmain)

end UnitaryQFT.Batch
