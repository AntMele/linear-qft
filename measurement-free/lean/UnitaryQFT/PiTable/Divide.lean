import UnitaryQFT.Fast.Complexity

/-! Approximate N/D by squaring the reciprocal square root. Normalization uses the leading bit of D, and the final truncation is a right shift. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

def shiftBy (k D t : ℕ) := 2*k + 2*exponent D - t
def raw (n N D t : ℕ) := (N * (iterate (n+8) D)^2) >>> shiftBy (n+8) D t

theorem residual_identity (hD : D ≤ 2^n) (hd : D ≠ 0) (ht : t ≤ n) (y : ℕ) :
    (N:ℝ) / D * 2^t - ↑(N*y^2) / (2:ℝ)^shiftBy (n+8) D t =
    (N:ℝ) / D * 2^t * Newton.residual (Newton.val (n+8) (scaled (n+8) D)) (Newton.val (n+8) y) := by
  have he : (2:ℝ)^shiftBy (n+8) D t * 2^t = (2^(n+8))^2 * 2^(2*exponent D) := by
    rw [←pow_add,←pow_mul,←pow_add,shiftBy,Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_comm (n+8) 2]
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Newton.residual,scaled_value (exponent_le hD),Newton.val]
  push_cast
  field_simp
  linear_combination (N:ℝ)*(D:ℝ)*(y:ℝ)^2*he

theorem raw_bound (hN : N ≤ D) (hD : D ≤ 2^n) (hd : D ≠ 0) (ht : t ≤ n) :
    (raw n N D t : ℝ) ≤ (N:ℝ)/D*2^t ∧
    (N:ℝ)/D*2^t ≤ (raw n N D t:ℝ) + 2 := by
  let y := iterate (n+8) D
  have ha := sequence_correct (normalized hD hd) (Newton.count (n+8))
  have hs : (N:ℝ) / D * 2^t ≤ 2^n := by
    have hu : (N:ℝ)/D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hN)
    exact (mul_le_of_le_one_left (by positivity) hu).trans (pow_le_pow_right₀ (by norm_num) ht)
  let r := Newton.residual (Newton.val (n+8) (scaled (n+8) D)) (Newton.val (n+8) y)
  have he : (N:ℝ)/D*2^t*r ≤ 1 := by
    calc
      _ ≤ (2:ℝ)^n*(64/2^(n+8)) :=
        mul_le_mul hs (ha.upper.trans (final_error (by omega))) ha.lower (by positivity)
      _ ≤ 1 := by rw [pow_add];field_simp;norm_num
  have hl : 0 ≤ (N:ℝ)/D*2^t*r := mul_nonneg (by positivity) ha.lower
  have heq := residual_identity (N:=N) hD hd ht y
  have hy := shift_bounds (shiftBy (n+8) D t) (N*y^2)
  change _ - _ = _ * r at heq
  change (↑((N*y^2) >>> shiftBy (n+8) D t):ℝ) ≤ _ ∧ _ ≤ (↑((N*y^2) >>> shiftBy (n+8) D t):ℝ) + 2
  constructor <;> linarith

end UnitaryQFT.Preprocessing.PiTable
