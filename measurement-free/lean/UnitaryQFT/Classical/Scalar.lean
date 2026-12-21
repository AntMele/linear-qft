import UnitaryQFT.Classical.Rad
import Mathlib.Data.Complex.Basic

/-! Exact complex arithmetic for comparing finite circuits to the Fourier matrix. -/
namespace UnitaryQFT.Preprocessing

structure Scalar (n : ℕ) where
  re : Rad n
  im : Rad n

namespace Scalar
variable {n : ℕ}

noncomputable def val (x : Scalar n) : ℂ := ⟨x.re.val, x.im.val⟩

def rat (q : ℚ) : Scalar n := ⟨.rat q, .rat 0⟩
def add (x y : Scalar n) : Scalar n := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : Scalar n) : Scalar n := ⟨x.re - y.re, x.im - y.im⟩
def conj (x : Scalar n) : Scalar n := ⟨x.re, -x.im⟩
def mul (x y : Scalar n) : Scalar n :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def power (x : Scalar n) : ℕ → Scalar n
  | 0 => rat 1
  | k+1 => mul (power x k) x

def within (x : Scalar n) (q : ℚ) : Bool :=
  (Rad.rat q - x.re).nonneg && (Rad.rat q + x.re).nonneg &&
  (Rad.rat q - x.im).nonneg && (Rad.rat q + x.im).nonneg

@[simp] theorem val_rat (q : ℚ) : (rat (n:=n) q).val = (q : ℂ) := by
  apply Complex.ext <;> simp [rat, val, Rad.val_rat]
@[simp] theorem val_add (x y : Scalar n) : (add x y).val = x.val + y.val := by
  apply Complex.ext <;> simp [add, val]
@[simp] theorem val_sub (x y : Scalar n) : (sub x y).val = x.val - y.val := by
  apply Complex.ext <;> simp [sub, val]
@[simp] theorem val_mul (x y : Scalar n) : (mul x y).val = x.val * y.val := by
  apply Complex.ext <;> simp [mul, val]
@[simp] theorem val_conj (x : Scalar n) : x.conj.val = starRingEnd ℂ x.val := by
  apply Complex.ext <;> simp [conj, val]
@[simp] theorem val_power (x : Scalar n) (k : ℕ) : (power x k).val = x.val ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, val_mul, ih, pow_succ]

@[simp] theorem within_iff (x : Scalar n) (q : ℚ) :
    within x q = true ↔ |x.val.re| ≤ (q : ℝ) ∧ |x.val.im| ≤ (q : ℝ) := by
  simp only [within, Bool.and_eq_true, Rad.nonneg_iff, Rad.val_sub', Rad.val_add',
    Rad.val_rat, val, abs_le]
  constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> repeat' first | constructor | linarith

end Scalar
end UnitaryQFT.Preprocessing
