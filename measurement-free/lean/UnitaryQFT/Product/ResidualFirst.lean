import UnitaryQFT.Product.ResidualInner
import UnitaryQFT.Product.ResidualShift
import UnitaryQFT.Product.MaskPhysical

/-! Joint guarantee for the first mask. A single truncation and
acceptance rule give both the uniform error and the spectral tail.
No assumption on the norm of the accepted amplitudes is needed. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open LinearQFT Finset Seed Mask
open scoped Real Classical ComplexConjugate

theorem mask_bounds (C : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (α₀ : ℝ), 0 < α₀ ∧ ∀ {α : ℝ}, 0 < α → α ≤ α₀ →
      ∃ (w₀ : ℕ), ∀ {w : ℕ}, w₀ ≤ w →
      ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
        (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ),
      k*m = 2*N → (∀ j i, |a j i| ≤ π/2^w) →
      let b := inner (Mask.translate F) F a (α*N)
      (∀ x, ‖b x - 1‖ ≤ 2*eta k m (α*N)) ∧
      (∑ u, ‖Product.coeff b u‖ ≤ 1) ∧
      Product.tail (sparse m (Fin k) t (ρ*N)) b ≤ Real.exp (-(ρ*t^2/80)*N) := by
  obtain ⟨α₀,w₀,hα₀,h₀⟩ := inner_spectral C ht hρ
  refine ⟨α₀,hα₀,?_⟩
  intro α hα ha
  obtain ⟨d,hd⟩ := width_for_cutoff C hα
  refine ⟨max d w₀,?_⟩
  intro w hw k m N R _ _ F a hN h
  obtain ⟨hw₁,hl⟩ := hd w ((le_max_left _ _).trans hw)
  exact ⟨inner_uniform _ _ _ hw₁ h (hl hN) (Mask.accepted_norm F a _),
    mass_shared _ (Mask.accepted_norm F a _),h₀ ha ((le_max_right _ _).trans hw) _ F a hN h⟩

end UnitaryQFT.Product.Residual
