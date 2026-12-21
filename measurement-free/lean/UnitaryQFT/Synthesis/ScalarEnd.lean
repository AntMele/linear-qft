import UnitaryQFT.Synthesis.ScalarBatch
import UnitaryQFT.Synthesis.Cores

/-!
The constants in the three finite-circuit hypotheses can be chosen
independently. The signed average needs neither normalization nor
padding. This reduction concerns existence of circuits only.
-/
noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT

variable {α : ℝ} {C K₁ K₂ K₃ G₁ G₂ G₃ : ℕ}

theorem finite_from_signed (hα : 0 < α) (hc : Cores K₁ G₁)
    (hs : SignedBatches α C K₂ G₂) (ht : ResidualTests K₃ G₃) :
    ∃ k g, FiniteImplementation k g := by
  obtain ⟨k,hp⟩ := signed_suffices hα hs
  let K := K₁ + k + K₃
  let G := G₁ + signedFactor G₂ + G₃
  refine ⟨_,_,finite_from_cores (K := K) (G := G) ?_ ?_ ?_⟩
  · intro p h₁ h₂
    obtain ⟨X,hx,hβ⟩ := hc p h₁ ((show K₁ ≤ K by unfold K;omega).trans h₂)
    exact ⟨X,hx.mono (Nat.mul_le_mul_right _ (by unfold G;omega)),hβ⟩
  · intro p l h₁ h₂ r hr
    have hu := hp p l h₁ ((Nat.mul_le_mul_right _ (by unfold K;omega : k ≤ K)).trans h₂) r hr
    exact hu.mono (Nat.mul_le_mul_right _ (by unfold G;omega)) le_rfl
  · intro p l h₁ h₂
    obtain ⟨t,wt,x,y,hx,hy,herr⟩ :=
      ht p l h₁ ((Nat.mul_le_mul_right _ (by unfold K;omega : K₃ ≤ K)).trans h₂)
    have h := Nat.mul_le_mul_right (2^p) (by unfold G;omega : G₃ ≤ G)
    exact ⟨t,wt.trans h,x,y,hx.mono h,hy.mono h,herr⟩

/-- Gate and workspace bounds for the QFT and its controlled version,
conditional on synthesis of the core, signed batch and residual tests. -/
theorem upper_from_signed (hα : 0 < α) (hc : Cores K₁ G₁)
    (hs : SignedBatches α C K₂ G₂) (ht : ResidualTests K₃ G₃) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n))) := by
  obtain ⟨_,_,h⟩ := finite_from_signed hα hc hs ht
  exact finite_upper h

theorem exponential_from_signed (hα : 0 < α) (hc : Cores K₁ G₁)
    (hs : SignedBatches α C K₂ G₂) (ht : ResidualTests K₃ G₃) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n) := by
  obtain ⟨_,_,h⟩ := finite_from_signed hα hc hs ht
  exact finite_exponential h

end UnitaryQFT.Dyadic
