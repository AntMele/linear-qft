import UnitaryQFT.Phases.Encoded

/-!
# Finite error bound for the signed average (Appendices D and J)

The auxiliary product below uses the *same* local residual as the input
product. The only hypotheses on the encoders concern their binary distances
and the selected zero rows. The bound holds for every fixed choice of K
in L = K - Kᵀ, so it also holds after averaging over K.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J K : Type} {s t : ℕ}

theorem mean_bound (f : Pair s → ℂ) {δ : ℝ} (hf : ∀ b, ‖f b‖ ≤ δ) :
    ‖coefficient f 0‖ ≤ δ := by
  simp only [coefficient, localMode, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add,
    χ_zero, mul_one, norm_div, norm_pow, Complex.norm_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm δ]
  simpa [Pair, sq] using norm_sum_bound univ f (fun i _ => hf i)

theorem centered_bound (f : Pair s → ℂ) {δ : ℝ} (hf : ∀ b, ‖f b - 1‖ ≤ δ) (b : Pair s) :
    ‖f b - coefficient f 0‖ ≤ 2*δ := by
  have he : coefficient (fun b => f b - 1) 0 = coefficient f 0 - 1 := by
    have hc := coefficient_constant (s := s) 1 0
    rw [if_pos rfl] at hc
    simp only [coefficient, sub_mul, sum_sub_distrib, sub_div]
    exact congrArg (coefficient f 0 - ·) hc
  have hm := mean_bound (fun b => f b - 1) hf
  rw [he] at hm
  rw [← sub_sub_sub_cancel_right (f b) (coefficient f 0) 1, two_mul]
  exact le_trans (norm_sub_le _ _) (add_le_add (hf b) hm)

variable [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- At step j the extra words are multiples of 2^(s-j-1). -/
def compensating (f : Pair s → ℂ) (E : Matrix K J ℤ) (a : Args I J)
    (j : ℕ) (i : K) (z : Word (j+1)) : ℂ :=
  f (scaled s (j+1) z.val, (-(E *ᵥ a.U) i : ℤ))

/-- The implemented signed average before the overall normalization.
Every selected mask uses the full product of imperfect compensating phases. -/
def implemented (t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ) (f : Pair s → ℂ) : Functional (Args I J) :=
  avg s fun r : J → Word s =>
    let a := shifted G H L x y (reps r)
    LinearMap.proj a - ∑ j ∈ range s, ∑ S ∈ masks L rows t,
      encoded s t j E S a (fullAux (compensating f E a j))

theorem auxiliary_error (t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ) {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (x y : I → ℤ) (f : Pair s → ℂ)
    (hE : BinaryDistance E (2*t)) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (hδ : ∀ b, ‖f b - 1‖ ≤ δ) :
    ‖implemented t G H L E rows x y f (residual f) - signed s t G H L rows x y (residual f)‖ ≤
      s * 2^Fintype.card J * (6^Fintype.card K * δ^(t+1)) := by
  let T (a : Args I J) (j : ℕ) (S : Finset J) :=
    encoded s t j E S a (fullAux (compensating f E a j))
  let D (r : J → Word s) : Functional (Args I J) :=
    let a := shifted G H L x y (reps r)
    ∑ j ∈ range s, ∑ S ∈ masks L rows t, (T a j S - projectAt s j S a)
  have he : implemented t G H L E rows x y f - signed s t G H L rows x y = -(avg s D) := by
    unfold implemented signed avg D
    rw [← smul_sub, ← sum_sub_distrib, ← smul_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    simp only [T, sum_sub_distrib]
    abel
  rw [← LinearMap.sub_apply, he, LinearMap.neg_apply, norm_neg, mul_assoc]
  apply avg_bound
  intro r
  simp only [D, LinearMap.sum_apply, LinearMap.sub_apply]
  conv_rhs => rw [← card_range s]
  refine norm_sum_bound _ _ fun j hj => ?_
  refine le_trans (norm_sum_bound _ _ (δ := 6^Fintype.card K * δ^(t+1)) ?_)
    (mul_le_mul_of_nonneg_right (masks_card _ _ _) (by positivity))
  intro S _
  let a := shifted G H L x y (reps r)
  exact encoded_error j (mem_range.mp hj) hE S a (compensating f E a j)
    (fun i => by simp [compensating, scaled, hzero]) f hf h₀ h₁ (fun _ _ => hδ _)

/-- The finite right-hand side of the signed average error estimate.
The first term comes from the imperfect compensations and the second from
the original high-order tail. -/
def budget (s t m n N : ℕ) (δ : ℝ) :=
  s * 2^m * (6^n * δ^(t+1)) + (1 + s * (2:ℝ)^m) * (2^N * (2*δ)^(t+1))

theorem implemented_error {G H : Matrix J I ℤ} (L : Matrix J J ℤ) {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (x y : I → ℤ) (f : Pair s → ℂ)
    (hG : BinaryDistance (encoder G H) t) (hE : BinaryDistance E (2*t))
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : 2*δ ≤ 1) (hδ : ∀ b, ‖f b - 1‖ ≤ δ) :
    ‖implemented t G H L E rows x y f (residual f) - coefficient f 0 ^ Fintype.card (I ⊕ J)‖ ≤
      budget s t (Fintype.card J) (Fintype.card K) (Fintype.card (I ⊕ J)) δ := by
  exact le_trans (norm_sub_le_norm_sub_add_norm_sub _
      (signed s t G H L rows x y (residual f)) _)
    (add_le_add (auxiliary_error _ _ _ _ _ _ _ f hE hzero hf h₀ (by linarith) hδ)
      (signed_error _ _ _ _ hG hrows f (mean_bound f hf)
        (by positivity : 0 ≤ 2*δ) h₁ (centered_bound f hδ)))

end UnitaryQFT.Batch
