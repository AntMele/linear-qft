import UnitaryQFT.Product.SecondAxisUniform

/-! Simultaneous analytic estimates for the actual two-mask transcript.
Choosing v first ensures the first-axis parameters may depend on the
second-axis rate, as needed in the subsequent selection of shifts. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real

theorem first_constants (C : ℕ) {t : ℝ} (ht : 0 < t) {dx : ℕ} (hx : 0 < dx) :
    ∃ (u w₀ : ℕ) (α₀ : ℝ), 0 < u ∧ 0 < α₀ ∧
    ∀ {α : ℝ}, α ≤ α₀ →
    ∀ {w k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
      (F : Seed.Family k C R),
      w₀ ≤ w → max u (2*dx) ≤ N → k*m = 2*N →
      ∀ z y, ∑ i, ∑ l ∈ univ \ Mask.sparse m (Fin k) (t/2) (((N/dx:ℕ):ℝ)/2),
        ‖coeff (bandModel F F w w (α*N) (α*N) z y i) l‖^2 ≤ 1/(2:ℝ)^(N/u) := by
  let ρ := 1/(2*(dx:ℝ))/2
  have hρ : 0 < ρ := by unfold ρ; positivity
  let c := ρ*(t/2)^2/80
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨u,hu,he⟩ := exponential_constants (by positivity : 0 < 2*c)
  obtain ⟨α₀,w₀,hα₀,ho⟩ := Transfer.perturbed_spectral C (by positivity : 0 < t/2) hρ
  refine ⟨u,w₀,α₀,hu,hα₀,?_⟩
  intro α hα w k m N R _ _ F hw hN hkm z y
  let f := bandModel (m:=m) F F w w (α*N) (α*N) z y
  have hr : ρ*N ≤ ((N/dx:ℕ):ℝ)/2 := by
    unfold ρ
    linarith [floor_budget hx ((le_max_right _ _).trans hN)]
  have he' : Real.exp (-c*N) ≤ 1/(2:ℝ)^(N/u) := by
    refine le_trans ?_ (he ((le_max_left _ _).trans hN))
    rw [show 2*c/2 = c by ring]
    linarith [Real.exp_pos (-c*N)]
  refine le_trans (sum_le_sum (fun i _ =>
    energy_mono (sparse_mono le_rfl hr) (f i))) ?_
  exact (ho hα hw F (outerAngles F w z y) (secondFactor F F w (α*N) z) hkm
    (Band.angle_le w _) (factor_norm F w _ z)).trans he'

theorem joint (C : ℕ) {t : ℝ} (ht : 0 < t) {dy : ℕ} (hy : 0 < dy) :
    ∃ v : ℕ, 0 < v ∧ ∀ {dx : ℕ}, 0 < dx →
    ∃ (u w N₀ : ℕ) (α : ℝ), 0 < u ∧ 0 < α ∧
    ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R] (F : Seed.Family k C R),
      N₀ ≤ N → m ≤ k → k*m = 2*N →
      let f := bandModel (m:=m) F F w w (α*N) (α*N)
      (∀ z y x, ∑ i, ‖f z y i x‖^2 ≤ 1) ∧
      (∀ x y, ‖Represent.mixed f x y - 1‖ ≤ 1/16) ∧
      (∀ z y, ∑ i, ∑ l ∈ univ \ Mask.sparse m _ (t/2) (((N/dx:ℕ):ℝ)/2),
        ‖coeff (f z y i) l‖^2 ≤ 1/(2:ℝ)^(N/u)) ∧
      (∀ x, ∑ l ∈ univ \ Mask.sparse m _ t ((N/dy:ℕ):ℝ),
        ‖coeff (Represent.mixed f x) l‖^2 ≤ 1/(2:ℝ)^(N/v)) := by
  obtain ⟨v,hv,a,b,ha,hb,h₂⟩ := second_constants C C ht hy
  refine ⟨v,hv,?_⟩
  intro dx hx
  obtain ⟨u,wx,c,hu,hc,h₁⟩ := first_constants C ht hx
  let α := min a (min b c)
  have hα := lt_min ha (lt_min hb hc)
  obtain ⟨wy,ny,hy'⟩ := h₂ (min_le_left a (min b c)) hα
    ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨wo,ho⟩ := Mask.width_for_cutoff C hα
  obtain ⟨no,hn⟩ := small_eta hα
  let w := max wo (max wx wy)
  let n := max no (max ny (max u (2*dx)))
  refine ⟨u,w,n,α,hu,hα,?_⟩
  intro k m N R _ _ F hN hmk hkm
  obtain ⟨hw,hl⟩ := ho w (le_max_left _ _)
  have hwx : wx ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hwy : wy ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hn' := (le_max_right _ _).trans hN
  refine ⟨model_norm F w _,model_near F hw (hl hkm) (hn ((le_max_left _ _).trans hN) hmk hkm),
    h₁ ((min_le_right _ _).trans (min_le_right _ _)) F hwx ((le_max_right _ _).trans hn') hkm,
    hy' F F hwy hwy ((le_max_left _ _).trans hn') hkm⟩

end UnitaryQFT.Product.SecondAxis
