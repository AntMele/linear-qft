import UnitaryQFT.Product.RepresentFair
import UnitaryQFT.Product.RepresentMass

/-! Changing the modulus of a dyadic circuit, including the two
uniform shifts. The error in the dyadic diagonal is carried through
without amplification. No assumption is made on other matrix entries. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Cyclic.Modular
variable {M p g : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def retained (p : ℕ) (H : W (2*p) I → W (2*p) I → ℂ) (x y : Grid M I) :=
  (mass p M I : ℂ) * residual p H x y

theorem retained_bound (hp : M+1 = 2^p) {H : W (2*p) I → W (2*p) I → ℂ}
    (hH : ∀ x y, ‖H x y‖ ≤ 1) (x y : Grid M I) : ‖retained p H x y‖ ≤ 1 := by
  rw [retained,norm_mul,Complex.norm_of_nonneg (mass_pos p M I).le]
  exact mul_le_one₀ (mass_le hp I) (norm_nonneg _) (residual_bound hH x y)

theorem retained_near (hp : M+1 = 2^p) (hi : 256 * Fintype.card I ≤ 2^p)
    {H : W (2*p) I → W (2*p) I → ℂ}
    (hH : ∀ x y, ‖H x y - 1‖ ≤ 1/8) (x y : Grid M I) :
    ‖retained p H x y - 1‖ ≤ 1/4 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mass p M I:ℂ) _).trans ?_
  rw [show retained p H x y - (mass p M I:ℂ) =
    (mass p M I:ℂ) * (residual p H x y - 1) by simp [retained,mul_sub]]
  rw [norm_mul,Complex.norm_of_nonneg (mass_pos p M I).le]
  have h := (mul_le_of_le_one_left (norm_nonneg _) (mass_le hp I)).trans
    (residual_near hp hi hH x y)
  exact (add_le_add h (mass_near hp hi)).trans (by norm_num)

/-- A single call to the original circuit suffices. All the arithmetic,
including the tests for invalid shifts, is uncomputed. -/
theorem transfer (hp : M+1 = 2^p) {H : W (2*p) I → W (2*p) I → ℂ}
    {U : Sq (W (2*p) I × W (2*p) I)} (hu : Compiles U g)
    {d : ℝ} (hc : ∀ x y, ‖U (x,y) (x,y) - wave x y * H x y‖ ≤ d) :
    ∃ V : Sq (W p I × W p I), Compiles V (g + 7000*p*Fintype.card I + 14) ∧
      ∀ x y : Grid M I, ‖V (enc p x,enc p y) (enc p x,enc p y) -
        wave x y * retained p H x y‖ ≤ d := by
  refine ⟨_,fair_cost hp hu,?_⟩
  intro x y
  let f (t u : Grid M I) := U (sampleX p t x,sampleY p u y) (sampleX p t x,sampleY p u y)
  let h (t u : Grid M I) := wave (sampleX p t x) (sampleY p u y) *
    H (sampleX p t x) (sampleY p u y)
  have he : ‖mean f - mean h‖ ≤ d := mean_sub (fun _ _ => hc _ _)
  have hf : fair p M U (enc p x,enc p y) = (mass p M I:ℂ) * mean f := by
    have hh : (Fintype.card (Grid M I):ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [fair_eq hp,mean,mass]
    push_cast
    unfold f
    field_simp
  have hh : mean h = wave x y * residual p H x y := by
    simp only [mean,h,phase_eq hp,residual,angle,mul_assoc,← Finset.mul_sum,mul_div_assoc]
  rw [diagonal_apply_eq,hf,retained,mul_left_comm (wave x y),← hh,← mul_sub,norm_mul,
    Complex.norm_of_nonneg (mass_pos p M I).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mass_le hp I)).trans he

end UnitaryQFT.Product.Represent
