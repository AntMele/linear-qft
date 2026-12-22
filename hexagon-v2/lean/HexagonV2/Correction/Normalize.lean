import HexagonV2.Correction.Select

/-!
# Rounding the acceptance probability

Use p random bits for a dyadic threshold a/2ᵖ. An equivalent way to
record rejection is to give opposite phases to the two values of
one further fair bit on rejection. Hence the mean phase is a/2ᵖ.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def acceptance (p : ℕ) (z : ℝ) : ℕ := ⌊(2:ℝ)^p/(2*z)⌋₊

def fraction (p : ℕ) (a : ℕ) : ℝ := a / (2:ℝ)^p

def signs (p a : ℕ) : Fin (2^(p+1)) → ℂ :=
  fourPhase (2^(p+1)) (2^p+a) (2^(p+1)) (2^(p+1))

theorem mean_signs {p a : ℕ} (h : a ≤ 2^p) :
    meanPhase (signs p a) = ↑(fraction p a) := by
  have ha : 2^p+a ≤ 2^(p+1) := by rw [pow_succ]; omega
  rw [signs,fourPhase_mean ha le_rfl le_rfl,fraction]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem rounding (p : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    let a := acceptance p z
    a ≤ 2^p ∧ fraction p a ∈ Set.Icc (0:ℝ) 1 ∧ |fraction p a * z - 1/2| ≤ 1/(2:ℝ)^p := by
  have h₀ : 0 < z := by linarith [hz.1]
  have hp : (0:ℝ) < 2 ^ p := by positivity
  let a := acceptance p z
  have hi : (a:ℝ) ≤ 2^p/(2*z) := Nat.floor_le (by positivity)
  have hj : 2^p/(2*z) < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : (a:ℝ) ≤ 2^p :=
    hi.trans (div_le_self hp.le (by linarith [hz.1]))
  refine ⟨by exact_mod_cast ha,⟨by unfold fraction; positivity,(div_le_one hp).mpr ha⟩,?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [div_lt_iff₀ (by positivity)] at hj
  change |(a:ℝ)/2^p * z - 1/2| ≤ 1/2^p
  rw [abs_le]
  constructor <;> field_simp <;> linarith [hz.2]

def normalizedCircuit (J : Op A B) (U : Sq B) (p a : ℕ) :=
  amplify (withPhaseRegister J (2^(p+1))) (applyPhase U (signs p a))

variable {J : Op A B} {U : Sq B} {V : Sq A}

theorem normalized_iso (hJ : IsIso J) (hU : IsIso U) (p a : ℕ) :
    IsIso (normalizedCircuit J U p a) :=
  amplify_iso (withPhaseRegister_iso hJ (by positivity))
    (applyPhase_iso hU (fourPhase_unit _ _ _))

theorem normalized_joint {p : ℕ} {z : ℝ} (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (he : ‖zeroBlock J U - (z:ℂ) • V‖ ≤ 1/(2:ℝ)^p) :
    let K := withPhaseRegister J (2^(p+1))
    let W := normalizedCircuit J U p (acceptance p z)
    ‖W * K - K * V‖^2 ≤ 40/(2:ℝ)^p := by
  let a := acceptance p z
  obtain ⟨ha,hf,hr⟩ := rounding p hz
  have hs : zeroBlock (withPhaseRegister J (2^(p+1))) (applyPhase U (signs p a)) =
      (fraction p a:ℂ) • zeroBlock J U := by rw [phase_block,mean_signs ha]
  have h₁ : ‖(fraction p a:ℂ) * (z:ℂ) - (2:ℂ)⁻¹‖ ≤ 1/(2:ℝ)^p := by
    rw [show (fraction p a:ℂ) * (z:ℂ) - (2:ℂ)⁻¹ =
      ↑(fraction p a*z-1/2) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
    exact hr
  have h₂ : ‖(fraction p a:ℂ)‖ * (1/(2:ℝ)^p) ≤ 1/(2:ℝ)^p := by
    rw [Complex.norm_real,Real.norm_of_nonneg hf.1]
    exact mul_le_of_le_one_left (by positivity) hf.2
  apply (amplify_scaled_bound (withPhaseRegister_iso hJ (by positivity))
    (applyPhase_iso hU (fourPhase_unit _ _ _)) hV hs he).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by norm_num : (0:ℝ) ≤ 20)).trans
    (le_of_eq (by ring))

end HexagonV2.Correction
