import UnitaryQFT.Fast.Multiply

/-! Quadratic convergence on the interval [1/4,1].
We use the residual 1-xy² so that the argument involves no
real square roots. The second term accounts for the shift
after each integer update. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

noncomputable section

def residual (x y : ℝ) := 1 - x*y^2
def step (x y : ℝ) := y*(3-x*y^2)/2

variable {x y z D : ℝ}

theorem exact_step (x y : ℝ) :
    residual x (step x y) = (3+residual x y)/4 * residual x y^2 := by
  unfold residual step
  ring

theorem bounded (hx : 1/4 ≤ x) (hy : 0 ≤ residual x y) : y ≤ 2 := by
  unfold residual at hy
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg y)]

theorem rounded (hx : 1/4 ≤ x) (hx' : x ≤ 1)
    (h : 0 ≤ residual x y) (hu : residual x y ≤ 3/4)
    (hz : 0 ≤ z) (hz' : z ≤ step x y) (hr : step x y ≤ z+1/D) (hd : 0 < D) :
    0 ≤ residual x z ∧ residual x z ≤ 15/16 * residual x y^2 + 4/D := by
  have hx₀ : 0 ≤ x := by linarith
  have hb : 0 ≤ residual x (step x y) := by rw [exact_step]; positivity
  have hs : step x y ≤ 2 := bounded hx hb
  have he : residual x z = residual x (step x y) + x*(step x y-z)*(step x y+z) := by
    unfold residual; ring
  have hp : 0 ≤ step x y-z := by linarith
  have hq : 0 ≤ step x y+z := by linarith
  rw [he]
  refine ⟨by positivity, add_le_add ?_ ?_⟩
  · rw [exact_step]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · calc
      _ ≤ 1*(1/D)*4 := mul_le_mul (mul_le_mul hx' (by linarith) hp (by norm_num))
        (by linarith) hq (by positivity)
      _ = _ := by ring

def cap (D : ℝ) (i : ℕ) := max ((3/4:ℝ)^(2^i)) (64/D)

theorem cap_le (hd : 128 ≤ D) (i : ℕ) : cap D i ≤ 3/4 := by
  apply max_le
  · simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
      (Nat.one_le_pow i 2 (by decide))
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem advance {e : ℝ} (hd : 128 ≤ D) (he : 0 ≤ e) {i : ℕ} (hu : e ≤ cap D i) :
    15/16 * e^2 + 4/D ≤ cap D (i+1) := by
  have hd' : 0 < D := by linarith
  have hd'' : 64/D ≤ 1 := by rw [div_le_iff₀ hd']; linarith
  have h₀ : 64/D ≤ cap D (i+1) := le_max_right _ _
  have h₁ : e^2 ≤ cap D (i+1) := by
    rcases le_max_iff.mp hu with h|h
    · apply le_trans _ (le_max_left _ _)
      rw [pow_succ _ i, pow_mul]
      exact pow_le_pow_left₀ he h _
    · exact (pow_le_of_le_one he (h.trans hd'') (by decide : 2 ≠ 0)).trans (h.trans h₀)
  rw [show (4:ℝ)/D = (64/D)/16 by ring]
  linarith

end
end Newton
end UnitaryQFT.Preprocessing.Fast
