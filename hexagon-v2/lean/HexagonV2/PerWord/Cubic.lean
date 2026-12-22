import HexagonV2.Erase.Family

/-!
# Amplifying one word before taking the tensor product

The reader in Appendix A.3 need only have mean success rate above
one half. We must obtain the scalar in the zero block exactly, as
the subsequent tensor product raises it to the number of words.
-/

noncomputable section
namespace HexagonV2.PerWord
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Correction HexagonV2.Erase
open HexagonV2.Simulation LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η z : ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {s p r q : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def gain (x : ℝ) := 3*x - 4*x^3

theorem deficit (x : ℝ) : 1 - gain x = (1-2*x)^2*(1+x) := by
  unfold gain
  ring

def scaled (p : ℕ) (z : ℝ) := fraction p (acceptance p z) * z

def gamma (p : ℕ) (z : ℝ) := gain (scaled p z)

theorem gamma_bounds (hp : 3 ≤ p) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    gamma p z ∈ Set.Icc (0:ℝ) 1 ∧ 1 - gamma p z ≤ 8*(1/(2:ℝ)^p)^2 := by
  obtain ⟨_,hb,h⟩ := rounding p hz
  let x := scaled p z
  have ht : 0 ≤ x := mul_nonneg hb.1 (by linarith [hz.1])
  have hu : x ≤ 1 := mul_le_one₀ hb.2 (by linarith [hz.1]) hz.2
  have hs : (1-2*x)^2 ≤ 4*(1/(2:ℝ)^p)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    change (x - 1/2)^2 ≤ _ at hh
    nlinarith
  have h₀ : 0 ≤ 1-gamma p z := by
    rw [gamma,deficit]
    exact mul_nonneg (sq_nonneg _) (by change 0 ≤ 1+x; linarith)
  have he : 1-gamma p z ≤ 8*(1/(2:ℝ)^p)^2 := by
    rw [gamma,deficit]
    change (1-2*x)^2*(1+x) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (1-2*x))]
  have hl : 1/(2:ℝ)^p ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by simpa [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
  have hn := pow_le_pow_left₀ (by positivity) hl 2
  exact ⟨⟨by linarith, by linarith⟩, he⟩

theorem gamma_power (hp : 3 ≤ p) (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    {k : ℕ} (hk : k ≤ 2^(p-1)) :
    gamma p z ^ k ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := gamma_bounds hp hz
  apply power_lower ha hb
  have h₁ : (k:ℝ)*2 ≤ 2^p := by
    exact_mod_cast (show k*2 ≤ 2^p by
      simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)] using
        Nat.mul_le_mul_right 2 hk)
  have h₂ : (8:ℝ) ≤ 2^p := by simpa [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  field_simp
  nlinarith

theorem cubic_exact {F : Sq A} (hF : IsIso F) (x : ℝ) :
    cubic ((x:ℂ) • F) = (gain x : ℂ) • F := by
  simp only [cubic,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,hF.gram,Matrix.mul_one]
  unfold gain
  push_cast
  module

end HexagonV2.PerWord
