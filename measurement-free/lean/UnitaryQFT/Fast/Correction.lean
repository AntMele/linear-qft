import UnitaryQFT.Fast.Normalize

/-! The squared approximation lies within one unit of the
radicand, from below. Only a single increment can be needed. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

variable {X : ℕ}

theorem close (hX : X ≤ 2^n) (hx : X ≠ 0) :
    let T := target (n+8) X (iterate (n+8) X)
    T^2 ≤ X ∧ (X:ℝ) < T^2+1 := by
  intro T
  have he := sequence_correct (normalized hX hx) (count (n+8))
  have hr : 0 ≤ (X:ℝ) - T^2 ∧ (X:ℝ) - T^2 < 1 := by
    unfold T
    rw [identity (exponent_le hX)]
    refine ⟨mul_nonneg (by positivity) he.lower,?_⟩
    calc
      _ ≤ (2:ℝ)^n*(64/2^(n+8)) := mul_le_mul (by exact_mod_cast hX)
        (he.upper.trans (final_error (by omega))) he.lower (by positivity)
      _ < 1 := by rw [pow_add]; field_simp; norm_num
  exact ⟨by linarith, by linarith⟩

def guess (n X : ℕ) := estimate (n+8) X (iterate (n+8) X)

theorem bracket (hX : X ≤ 2^n) (hx : X ≠ 0) :
    guess n X ≤ Nat.sqrt X ∧ Nat.sqrt X < guess n X+2 := by
  let T := target (n+8) X (iterate (n+8) X)
  have he : (guess n X:ℝ) ≤ T ∧ T ≤ (guess n X:ℝ)+1 :=
    shift_bounds (2*(n+8)-exponent X) (scaled (n+8) X * iterate (n+8) X)
  obtain ⟨hl,hu⟩ := close hX hx
  have h₀ : (0:ℝ) ≤ guess n X := by positivity
  have h₁ : 0 ≤ T := h₀.trans he.1
  constructor
  · rw [Nat.le_sqrt]
    have hb := (pow_le_pow_left₀ h₀ he.1 2).trans hl
    rw [sq] at hb
    exact_mod_cast hb
  · rw [Nat.sqrt_lt]
    have hb : (X:ℝ) < (guess n X+2:ℝ)*(guess n X+2) := by
      have hh := pow_le_pow_left₀ h₁ he.2 2
      change (X:ℝ) < T^2+1 at hu
      nlinarith
    exact_mod_cast hb

def corrected (X r : ℕ) := if (r+1)*(r+1) ≤ X then r+1 else r

theorem corrected_eq (hX : X ≤ 2^n) (hx : X ≠ 0) :
    corrected X (guess n X) = X.sqrt := by
  obtain ⟨hl,hu⟩ := bracket hX hx
  unfold corrected
  split
  · rename_i h
    have := Nat.le_sqrt.mpr h
    omega
  · rename_i h
    have := Nat.sqrt_lt.mpr (not_le.mp h)
    omega

end Newton
end UnitaryQFT.Preprocessing.Fast
