import UnitaryQFT.Product.BaseWeights
import UnitaryQFT.Product.Converse

/-! Appendix H. The zero frequency uses the ordinary spectral
estimate on the base graph. At every other frequency the same
choice of shifts controls all rectangular sums. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset
open scoped Classical Real

variable {I : Type} [Fintype I] {h p L g : ℕ} [NeZero p]
  (σ : Fin h → Equiv.Perm I)

private theorem abs_budget (hh : h ≤ (2^L)^2) :
    (h:ℝ) ≤ 18*√(h:ℝ)*2^L := by
  have he : √(h:ℝ) ≤ (2:ℝ)^L := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hh⟩
  calc
    _ = √(h:ℝ)*√(h:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ √(h:ℝ)*(2:ℝ)^L := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ √(h:ℝ)*(2:ℝ)^L by positivity]

private theorem energy_budget (h : ℕ) (hg : 1224*(L+1) ≤ g) :
    (68*((L:ℝ)+1)*(18*√(h:ℝ)))^2 ≤ (g:ℝ)^2*h := by
  have he : 1224*((L:ℝ)+1) ≤ (g:ℝ) := by exact_mod_cast hg
  rw [mul_pow,mul_pow 18,Real.sq_sqrt (by positivity)]
  calc
    _ = (1224*((L:ℝ)+1))^2*h := by ring
    _ ≤ _ := by gcongr

theorem Good.modes [Nonempty I] (hg : Good σ)
    (hp : p ≤ 2^(Fintype.card I)) (hh : h ≤ (2^L)^2) (hb : 1224*(L+1) ≤ g) :
    ∃ s : I × Fin h → ZMod p, ∀ k : ZMod p, ∀ x : I → ℂ, (k = 0 → ∑ u, x u = 0) →
      ∑ v, ‖∑ j, characters s k (v,j)*x (σ j v)‖^2 ≤
        (g:ℝ)^2*h * ∑ v, ‖x v‖^2 := by
  obtain ⟨s,hs⟩ := hg.shifted σ hp
  refine ⟨s,fun k x hx => ?_⟩
  by_cases hk : k = 0
  · simp only [hk,characters,mul_zero,neg_zero,AddChar.map_zero_eq_one,one_mul]
    refine (hg.complex σ x (hx hk)).trans ?_
    have h3 : 3 ≤ (g:ℝ) := by exact_mod_cast (show 3 ≤ g by omega)
    have h9 : (9:ℝ) ≤ (g:ℝ)^2 := by nlinarith
    gcongr
  simp_rw [← apply_weighted σ (characters s k) x]
  have hw := Converse.complex_energy (weighted σ (characters s k)) (D := 18*√(h:ℝ)) (L := L)
    (by positivity)
    (fun v => (rows σ _ (char_bound s k) v).trans (abs_budget hh))
    (fun u => (cols σ _ (char_bound s k) u).trans (abs_budget hh))
    (hs k hk) x
  exact hw.trans (mul_le_mul_of_nonneg_right (energy_budget h hb) (by positivity))

end UnitaryQFT.Product.Cyclic.Base
