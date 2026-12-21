import UnitaryQFT.Phases.Cancellation

/-!
# The signed average as a linear map on functions

We now apply the actual shifts of the arguments. Orthogonality recovers
the character multiplier proved in Cancellation.lean. The norm bound counts
all masks, including ones omitted by the necessary condition.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq J] {s t : ℕ}

abbrev Functional (P : Type) := (P → ℂ) →ₗ[ℂ] ℂ

def avg (s : ℕ) (T : (J → Word s) → Functional P) : Functional P :=
  (((2:ℂ)^s)^Fintype.card J)⁻¹ • ∑ r, T r

theorem avg_apply (s : ℕ) (T : (J → Word s) → Functional P) (F : P → ℂ) :
    avg s T F = (∑ r, T r F) / ((2:ℂ)^s)^Fintype.card J := by
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, div_eq_inv_mul]

theorem norm_sum_bound {A : Type} (S : Finset A) (f : A → ℂ)
    {δ : ℝ} (h : ∀ i ∈ S, ‖f i‖ ≤ δ) : ‖∑ i ∈ S, f i‖ ≤ S.card * δ := by
  refine le_trans (norm_sum_le _ _) ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ δ h

theorem avg_bound (s : ℕ) (T : (J → Word s) → Functional P) (F : P → ℂ)
    {δ : ℝ} (h : ∀ r, ‖T r F‖ ≤ δ) : ‖avg s T F‖ ≤ δ := by
  rw [avg_apply, norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm δ]
  simpa using norm_sum_bound univ (fun r => T r F) (fun r _ => h r)

structure Args (I J : Type) where
  X : I → ℤ
  Y : I → ℤ
  U : J → ℤ
  Z : J → ℤ

def reps (r : J → Word s) : J → ℤ := fun i => (r i).val

def shifted (G H : Matrix J I ℤ) (L : Matrix J J ℤ) (x y : I → ℤ)
    (r : J → ℤ) : Args I J :=
  ⟨x + Gᵀ *ᵥ r, y + Hᵀ *ᵥ r, -r, G *ᵥ (y + Hᵀ *ᵥ r) + H *ᵥ x + L *ᵥ r⟩

def mode (s : ℕ) (u v : I → ℤ) (c d : J → ℤ) (a : Args I J) : ℂ :=
  χ ((u ⬝ᵥ a.X + v ⬝ᵥ a.Y + c ⬝ᵥ a.U + d ⬝ᵥ a.Z : ℤ) : Word s)

def shiftZ (s k : ℕ) (a : Args I J) (z : J → Word k) : Args I J :=
  {a with Z := a.Z + (2:ℤ)^(s-k) • reps z}

def projectAt (s j : ℕ) (S : Finset J) (a : Args I J) : Functional (Args I J) :=
  avg (j+1) fun z =>
    χ ((-(plane j S ⬝ᵥ reps z) : ℤ) : Word (j+1)) •
      LinearMap.proj (shiftZ s (j+1) a z)

theorem scale_int {k : ℕ} (h : k ≤ s) (x : ℤ) :
    χ (((2:ℤ)^(s-k) * x : ℤ) : Word s) = χ (x : Word k) := by
  cases x with
  | ofNat n => simpa [scaled] using χ_scaled h n
  | negSucc n =>
    rw [Int.negSucc_eq, mul_neg, Int.cast_neg, Int.cast_neg, χ_neg, χ_neg]
    simpa [scaled] using congrArg (starRingEnd ℂ) (χ_scaled h (n+1))

theorem project_mode (j : ℕ) (hj : j < s) (S : Finset J) (a : Args I J)
    (u v : I → ℤ) (c d : J → ℤ) :
    projectAt s j S a (mode s u v c d) = mode s u v c d a * projection d j S := by
  have he (z : J → Word (j+1)) :
      χ ((-(plane j S ⬝ᵥ reps z) : ℤ) : Word (j+1)) *
        mode s u v c d (shiftZ s (j+1) a z) =
      mode s u v c d a * χ (((0 : ℤ) + (d - plane j S) ⬝ᵥ reps z : ℤ) : Word (j+1)) := by
    simp only [mode, shiftZ, dotProduct_add, dotProduct_smul, smul_eq_mul,
      zero_add, sub_dotProduct]
    rw [sub_eq_add_neg (d ⬝ᵥ reps z)]
    rw [← add_assoc, Int.cast_add, χ_add, scale_int hj, Int.cast_add _ (-_)]
    rw [χ_add _ ((-(_ : ℤ) : ℤ) : Word (j+1))]
    ring
  unfold projectAt
  rw [avg_apply]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, he]
  rw [← mul_sum, mul_div_assoc]
  have hm := meanDot (J := J) (j+1) 0 (d - plane j S)
  rw [Int.cast_zero, χ_zero, one_mul] at hm
  exact congrArg (mode s u v c d a * ·) hm

omit [Fintype I] in
theorem project_bound (s j : ℕ) (S : Finset J) (a : Args I J)
    (F : Args I J → ℂ) {δ : ℝ} (h : ∀ p, ‖F p‖ ≤ δ) :
    ‖projectAt s j S a F‖ ≤ δ := by
  apply avg_bound
  intro z
  simpa only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, norm_mul,
    norm_χ, one_mul] using h (shiftZ s (j+1) a z)

/-- The signed average at given input x,y and fixed choice of L. -/
def signed (s t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ) : Functional (Args I J) :=
  avg s fun r : J → Word s =>
    let a := shifted G H L x y (reps r)
    LinearMap.proj a - ∑ j ∈ range s, ∑ S ∈ masks L rows t, projectAt s j S a

theorem signed_mode (s t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y u v : I → ℤ) (c d : J → ℤ) :
    signed s t G H L rows x y (mode s u v c d) =
      signedCharacter s t G H L rows x y u v c d := by
  have he (a : Args I J) :
      mode s u v c d a - (∑ j ∈ range s, ∑ S ∈ masks L rows t,
        projectAt s j S a (mode s u v c d)) =
      mode s u v c d a * (1 - ∑ j ∈ range s, ∑ S ∈ masks L rows t, projection d j S) := by
    rw [mul_sub, mul_one, mul_sum]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [mul_sum]
      exact sum_congr rfl fun S _ => project_mode j (mem_range.mp hj) S a u v c d
  rw [signed, avg_apply]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply, he]
  rw [← sum_mul, mul_div_right_comm]
  rfl

theorem masks_card (L : Matrix J J ℤ) (rows : Finset J → Finset J) (t : ℕ) :
    ((masks L rows t).card : ℝ) ≤ 2 ^ Fintype.card J := by
  unfold masks
  norm_cast
  exact le_trans (card_filter_le _ _) (by simp)

theorem signed_bound (s t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ) (F : Args I J → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a, ‖F a‖ ≤ δ) :
    ‖signed s t G H L rows x y F‖ ≤ (1 + s * (2:ℝ)^Fintype.card J) * δ := by
  apply avg_bound
  intro r
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [add_mul, one_mul, mul_assoc]
  refine le_trans (norm_sub_le _ _) (add_le_add (h _) ?_)
  conv_rhs => rw [← card_range s]
  refine norm_sum_bound _ _ fun j _ => ?_
  exact le_trans (norm_sum_bound _ _ fun S _ => project_bound _ _ _ _ F h)
    (mul_le_mul_of_nonneg_right (masks_card _ _ _) hδ)

end UnitaryQFT.Batch
