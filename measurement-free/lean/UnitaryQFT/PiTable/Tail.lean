import UnitaryQFT.PiTable.Arc

/-! After n pairs the remaining series is at most 2⁻⁴ⁿ. Applying this bound for b = 2 and b = 3 gives an approximation to π/4 from below. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

open Filter

theorem arctan_bound (hb : 2 ≤ b) (n : ℕ) :
    series b 0 n ≤ Real.arctan (b:ℝ)⁻¹ ∧
    Real.arctan (b:ℝ)⁻¹ ≤ series b 0 n + 1/2^(4*n) := by
  have he : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hx : ‖(b:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have ht : Tendsto (fun j => 2*(n+j)) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun j => by dsimp;omega) tendsto_id
  have hs : Tendsto (fun j => series b 0 (n+j)) atTop (nhds (Real.arctan (b:ℝ)⁻¹)) := by
    simp_rw [←even_sum hb]
    exact (Real.hasSum_arctan hx).tendsto_sum_nat.comp ht
  constructor
  · apply ge_of_tendsto hs
    exact Eventually.of_forall fun j => by
      rw [split];exact le_add_of_nonneg_right (div_nonneg (bounded hb _ _).1 (by positivity))
  · apply le_of_tendsto hs
    exact Eventually.of_forall fun j => by
      rw [split]
      exact add_le_add le_rfl ((div_le_div_of_nonneg_right (bounded hb _ _).2 (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) he _)))

theorem combined (n : ℕ) :
    series 2 0 n + series 3 0 n ≤ π/4 ∧
    π/4 ≤ series 2 0 n + series 3 0 n + 2/2^(4*n) := by
  have h2 := arctan_bound (b:=2) (by decide) n
  have h3 := arctan_bound (b:=3) (by decide) n
  rw [←Real.arctan_inv_2_add_arctan_inv_3]
  push_cast at h2 h3
  rw [div_eq_mul_inv (2:ℝ)]
  rw [one_div] at h2 h3
  constructor <;> linarith

end UnitaryQFT.Preprocessing.PiTable
