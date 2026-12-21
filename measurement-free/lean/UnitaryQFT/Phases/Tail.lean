import UnitaryQFT.Phases.Expansion

/-!
# Error from the terms above the cutoff

This file gives the finite bounds in Appendix D. The proof uses the actual
product expansion, the sparse character identity, and a count of the omitted
subsets. No Fourier support or cancellation hypothesis is imposed on f.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J A P : Type} {s t : ℕ}

section Truncation

variable [Fintype A] [DecidableEq A]

def piece (μ : ℂ) (S : Finset A) (f : A → ℂ) : ℂ :=
  ∏ i, if i ∈ S then f i - μ else μ

def truncated (μ : ℂ) (t : ℕ) (f : A → ℂ) : ℂ :=
  ∑ S ∈ (univ : Finset A).powerset with S.card ≤ t, piece μ S f

theorem piece_eq (μ : ℂ) (S : Finset A) (f : A → ℂ) :
    piece μ S f = (∏ i ∈ S, (f i - μ)) * ∏ _i ∈ univ \ S, μ := by
  simp only [piece, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

theorem prod_expansion (μ : ℂ) (f : A → ℂ) :
    ∏ i, f i = ∑ S ∈ (univ : Finset A).powerset, piece μ S f := by
  simpa only [piece_eq, sub_add_cancel] using
    (Finset.prod_add (fun i => f i - μ) (fun _ => μ) univ)

theorem tail_bound {μ : ℂ} {δ : ℝ} (hμ : ‖μ‖ ≤ 1) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (t : ℕ) (f : A → ℂ) (hf : ∀ i, ‖f i - μ‖ ≤ δ) :
    ‖(∏ i, f i) - truncated μ t f‖ ≤ 2 ^ Fintype.card A * δ^(t+1) := by
  have he := sum_filter_add_sum_filter_not (univ : Finset A).powerset
    (fun S => S.card ≤ t) (fun S => piece μ S f)
  rw [prod_expansion μ, ← he, truncated, add_sub_cancel_left]
  refine le_trans (norm_sum_bound _ _ (δ := δ^(t+1)) ?_) ?_
  · intro S hS
    have hs : t+1 ≤ S.card := Nat.lt_of_not_ge (mem_filter.mp hS).2
    rw [piece_eq, norm_mul, norm_prod, norm_prod]
    have hn : (∏ i ∈ S, ‖f i - μ‖) ≤ δ^S.card := by
      simpa using prod_le_prod (s := S) (f := fun i => ‖f i - μ‖) (g := fun _ => δ)
        (fun _ _ => norm_nonneg _) (fun i _ => hf i)
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) ?_
    · exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hμ)
    · exact hn.trans (pow_le_pow_of_le_one h₀ h₁ hs)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_cast
    exact le_trans (card_filter_le _ _) (by simp)

theorem truncated_ones (t : ℕ) : truncated 1 t (fun _ : A => 1) = 1 := by
  unfold truncated
  rw [sum_eq_single ∅]
  · simp [piece]
  · intro S _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  · simp

end Truncation

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def residual (f : Pair s → ℂ) : Args I J → ℂ := factors (fun _ => f)

def low (t : ℕ) (f : Pair s → ℂ) (a : Args I J) : ℂ :=
  truncated (coefficient f 0) t (fun i => f (pairAt a i))

/-- The sum of the low-order terms reduces to its constant coefficient. -/
theorem signed_low {G H : Matrix J I ℤ} (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ)
    (h : BinaryDistance (encoder G H) t)
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (f : Pair s → ℂ) :
    signed s t G H L rows x y (low t f) = coefficient f 0 ^ Fintype.card (I ⊕ J) := by
  let μ := coefficient f 0
  let g (S : Finset (I ⊕ J)) (i : I ⊕ J) (b : Pair s) := if i ∈ S then f b - μ else μ
  have he : (low t f : Args I J → ℂ) =
      ∑ S ∈ (univ : Finset (I ⊕ J)).powerset with S.card ≤ t, factors (g S) := by
    funext a
    simp only [low, truncated, piece, Finset.sum_apply, factors, μ, g]
  have hg (S : Finset (I ⊕ J)) (hs : S.card ≤ t) :
      signed s t G H L rows x y (factors (g S)) = ∏ i, coefficient (g S i) 0 :=
    signed_sparse L rows x y h hrows _ S hs fun j hj => ⟨μ, by simp [g, hj]⟩
  rw [he, map_sum, sum_eq_single ∅]
  · rw [hg _ (by simp)]
    have hz (i : I ⊕ J) : g ∅ i = fun _ => μ := by simp [g]
    simp only [hz, coefficient_constant, ↓reduceIte, prod_const, card_univ, μ]
  · intro S hS hn
    rw [hg S (mem_filter.mp hS).2]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hz : g S i = fun b => f b - coefficient f 0 := by simp [g, hi, μ]
    exact prod_eq_zero (mem_univ i) (by rw [hz, coefficient_center])
  · simp

/-- Finite error bound before introducing imperfect compensating phases. -/
theorem signed_error {G H : Matrix J I ℤ} (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ)
    (h : BinaryDistance (encoder G H) t)
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (f : Pair s → ℂ) (hμ : ‖coefficient f 0‖ ≤ 1)
    {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (hf : ∀ b, ‖f b - coefficient f 0‖ ≤ δ) :
    ‖signed s t G H L rows x y (residual f) - coefficient f 0 ^ Fintype.card (I ⊕ J)‖ ≤
      (1 + s * (2:ℝ)^Fintype.card J) * (2^Fintype.card (I ⊕ J) * δ^(t+1)) := by
  rw [← signed_low L rows x y h hrows, ← map_sub]
  exact signed_bound _ _ _ _ _ _ _ _ _ (by positivity) fun a =>
    tail_bound hμ h₀ h₁ t (fun i => f (pairAt a i)) (fun _ => hf _)

end UnitaryQFT.Batch
