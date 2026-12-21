import UnitaryQFT.Classical.Scalar
import LinearQFT.Fourier.Digits

/-! Exact trigonometric coordinates for the positive-sign binary QFT.
The pair recurrence computes the two adjacent cosines with a single
recursive call per level. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT
open scoped Real

namespace Rad

noncomputable def angle (n : ℕ) := π / 2^(n+1)

theorem angle_le (n : ℕ) : angle n ≤ π/2 := by
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ n+1 by omega)

theorem root_cos (n : ℕ) : root n = 2*Real.cos (angle n) := by
  induction n with
  | zero => simp [root,angle]
  | succ n ih =>
    have hh : angle n = 2 * angle (n+1) := by unfold angle; rw [pow_succ 2 (n+1)]; ring
    have hc : 0 ≤ Real.cos (angle (n+1)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        ((neg_nonpos.mpr (by positivity)).trans (by unfold angle; positivity)) (angle_le _)
    rw [root, ih, hh, Real.cos_two_mul]
    rw [show (2:ℝ) + 2*(2*Real.cos (angle (n+1))^2-1) =
      (2*Real.cos (angle (n+1)))^2 by ring,Real.sqrt_sq (by positivity)]

def cosine (n : ℕ) : Rad (n+1) := rat (1/2) * tower n (by omega)

theorem val_cosine (n : ℕ) : (cosine n).val = Real.cos (angle n) := by
  rw [cosine,val_mul',val_rat,val_tower,root_cos]
  push_cast
  ring

/-- After k steps the arguments are 2^k times the original angle
and one original angle less. -/
def adjacent (n : ℕ) : ℕ → Rad (n+1) × Rad (n+1)
  | 0 => (cosine n, rat 1)
  | k+1 =>
    let z := adjacent n k
    (rat 2*z.1*z.1 - rat 1, rat 2*z.1*z.2 - cosine n)

theorem val_adjacent (n k : ℕ) :
    (adjacent n k).1.val = Real.cos (2^k * angle n) ∧
    (adjacent n k).2.val = Real.cos (2^k * angle n - angle n) := by
  induction k with
  | zero => simp [adjacent,val_cosine,val_rat]
  | succ k ih =>
    let t := (2:ℝ)^k * angle n
    have he : 2^(k+1) * angle n = 2*t := by unfold t; rw [pow_succ]; ring
    simp only [adjacent,val_sub',val_mul',val_rat,ih.1,ih.2,val_cosine,he]
    push_cast
    constructor
    · rw [Real.cos_two_mul]; unfold t; ring
    · change 2*Real.cos t*Real.cos (t-angle n) - Real.cos (angle n) =
        Real.cos (2*t-angle n)
      rw [show 2*t-angle n = t+(t-angle n) by ring, Real.cos_add]
      have h := Real.cos_sub t (t-angle n)
      rw [sub_sub_cancel] at h
      linear_combination -h

def sine (n : ℕ) : Rad (n+1) := (adjacent n n).2

theorem val_sine (n : ℕ) : (sine n).val = Real.sin (angle n) := by
  have he : (2:ℝ)^n * angle n = π/2 := by
    unfold angle
    rw [pow_succ]
    field_simp
  rw [sine,(val_adjacent n n).2,he,Real.cos_pi_div_two_sub]

end Rad

def angleUnit (n : ℕ) : Scalar (n+1) := ⟨Rad.cosine n, Rad.sine n⟩

theorem angleUnit_val (n : ℕ) : (angleUnit n).val = phase (Rad.angle n) := by
  apply Complex.ext <;> simp [angleUnit,Scalar.val,Rad.val_cosine,Rad.val_sine,phase,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

def scaleUnit (n : ℕ) : Scalar (n+1) :=
  ⟨Rad.rat (1/2) * Rad.tower 1 (by omega), Rad.rat 0⟩

theorem scaleUnit_val (n : ℕ) : (scaleUnit n).val = sc 1 := by
  have he : 1/2 * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
    have hh := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
    field_simp
    exact Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [scaleUnit,Scalar.val,Rad.val_tower,Rad.root,Rad.val_rat,sc,← one_div,he]

theorem angleUnit_pow (n : ℕ) (z : Word n) :
    ((angleUnit n).val)^(4*z.val) = χ z := by
  rw [angleUnit_val,χ_turn,turn,phase,phase,←Complex.exp_nat_mul]
  congr 1
  unfold Rad.angle
  push_cast
  rw [pow_succ]
  ring

/-- Row x and column y of the normalized, positive-sign transform.
The construction also applies to the trivial one-dimensional transform. -/
def exactQft (n : ℕ) (x y : Word n) : Scalar (n+1) :=
  ((scaleUnit n).power n).mul ((angleUnit n).power (4*(y*x).val))

@[simp] theorem exactQft_val (n : ℕ) (x y : Word n) :
    (exactQft n x y).val = qft n x y := by
  rw [exactQft,Scalar.val_mul,Scalar.val_power,Scalar.val_power,
    scaleUnit_val,angleUnit_pow,←sc_digits,qft_apply]

end UnitaryQFT.Preprocessing
