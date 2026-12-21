import UnitaryQFT.Product.SecondAxisBand

/-! Appendix G.3. The second-axis rate v is chosen before the first-axis
parameters. The same rate works for every sufficiently small outer
acceptance fraction and every sufficiently large outer band width. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real

theorem second_constants (C D : ℕ) {t : ℝ} (ht : 0 < t) {dy : ℕ} (hy : 0 < dy) :
    ∃ v : ℕ, 0 < v ∧ ∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧
    ∀ {α β : ℝ}, α ≤ α₀ → 0 < β → β ≤ β₀ →
    ∃ w₀ N₀ : ℕ, ∀ {w wi k m N : ℕ} {R S : Type}
      [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
      (F : Seed.Family k C R) (H : Seed.Family k D S),
      w₀ ≤ w → w₀ ≤ wi → N₀ ≤ N → k*m = 2*N →
      ∀ x, energy (Mask.sparse m (Fin k) t ((N/dy:ℕ):ℝ))
        (Represent.mixed (bandModel F H w wi (α*N) (β*N)) x) ≤ 1/(2:ℝ)^(N/v) := by
  let ρ := 1/(2*(dy:ℝ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hc : 0 < rate t ρ := by unfold rate; positivity
  obtain ⟨v,hv,he⟩ := exponential_constants hc
  obtain ⟨α₀,hα₀,ho⟩ := Mask.count_constants C (by positivity : 0 < rate t ρ/4)
  obtain ⟨β₀,hβ₀,hi⟩ := Residual.mask_bounds D (by positivity : 0 < t/2/2)
    (by positivity : 0 < ρ/2/2)
  obtain ⟨u,hu⟩ := angle_constants ht hρ
  refine ⟨v,hv,α₀,β₀,hα₀,hβ₀,?_⟩
  intro α β hα hβ hβ'
  obtain ⟨ui,hui⟩ := hi hβ hβ'
  refine ⟨max u ui,max v (2*dy),?_⟩
  intro w wi k m N R S _ _ _ _ F H hw hwi hN hkm x
  have hi' (r : Planes R m) := hui ((le_max_right _ _).trans hwi) H (innerAngles F H wi r)
    hkm (Band.angle_le wi _)
  have he' := he ((le_max_left _ _).trans hN)
  have hg := ho hα F hkm
  refine (energy_mono (sparse_mono le_rfl (floor_budget hy ((le_max_right _ _).trans hN)))
    _).trans ?_
  refine le_trans (mixed_energy F (outerAngles F w) (secondFactor F H wi (β*N))
    (α*N) x _ ?_) ((count_budget hg).trans he')
  intro z u' s r q
  exact branch_energy _ _ _ _ ht.le hρ.le hkm (compatible F w) (fun x => Band.angle_le w x)
    (hu ((le_max_left _ _).trans hw)) (fun r => (hi' r).2.1) (fun r => (hi' r).2.2)
    z u' x s r q

end UnitaryQFT.Product.SecondAxis
