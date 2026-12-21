import UnitaryQFT.Fast.Residual

/-! The integer update for an inverse square root uses three
products and one right shift. All iterates are rounded down. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

variable {x y i : ℕ}

noncomputable def val (k x : ℕ) := (x:ℝ)/2^k

structure Input (k x : ℕ) : Prop where
  large : 7 ≤ k
  lower : 1/4 ≤ val k x
  upper : val k x ≤ 1

structure Accurate (k x i y : ℕ) : Prop where
  lower : 0 ≤ residual (val k x) (val k y)
  upper : residual (val k x) (val k y) ≤ cap (2^k) i

theorem Input.bits (h : Input k x) : x ≤ 2^k := by
  have he := h.upper
  rw [val,div_le_iff₀ (by positivity),one_mul] at he
  exact_mod_cast he

theorem Input.size (h : Input k x) : (128:ℝ) ≤ 2^k :=
  (show (128:ℝ) = 2^7 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) h.large)

theorem Accurate.bits (h : Input k x) (hy : Accurate k x i y) : y ≤ 2*2^k := by
  have he := bounded h.lower hy.lower
  rw [val,div_le_iff₀ (by positivity)] at he
  exact_mod_cast he

theorem Accurate.square (hy : Accurate k x i y) : x*y^2 ≤ 2^(3*k) := by
  have he := hy.lower
  rw [residual,sub_nonneg,val,val,div_pow,div_mul_div_comm,←pow_mul,←pow_add,
    div_le_iff₀ (by positivity),one_mul,show k+k*2 = 3*k by omega] at he
  exact_mod_cast he

def numerator (k x y : ℕ) := y*(3*2^(3*k)-x*y^2)

def improve (k x y : ℕ) := numerator k x y >>> (3*k+1)

theorem shift_bounds (k x : ℕ) :
    (↑(x >>> k):ℝ) ≤ x/2^k ∧ (x:ℝ)/2^k ≤ ↑(x >>> k) + 1 := by
  rw [Nat.shiftRight_eq_div_pow,le_div_iff₀' (by positivity),div_le_iff₀' (by positivity)]
  exact ⟨by exact_mod_cast Nat.mul_div_le x (2^k),
    by exact_mod_cast (Nat.lt_mul_div_succ x (show 0 < 2^k by positivity)).le⟩

theorem improve_bounds (hy : Accurate k x i y) :
    val k (improve k x y) ≤ step (val k x) (val k y) ∧
    step (val k x) (val k y) ≤ val k (improve k x y) + 1/2^k := by
  have he : step (val k x) (val k y) = (numerator k x y:ℝ)/2^(3*k+1)/2^k := by
    have hh := hy.square
    rw [step,val,val,numerator,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add _ (3*k),mul_comm 3 k,pow_mul _ k 3]
    field_simp
  obtain ⟨hl,hu⟩ := shift_bounds (3*k+1) (numerator k x y)
  rw [he,val,improve,←add_div]
  exact ⟨div_le_div_of_nonneg_right hl (by positivity),
    div_le_div_of_nonneg_right hu (by positivity)⟩

theorem improve_correct (h : Input k x) (hy : Accurate k x i y) :
    Accurate k x (i+1) (improve k x y) := by
  obtain ⟨hl,hu⟩ := improve_bounds hy
  obtain ⟨he,hb⟩ := rounded h.lower h.upper hy.lower
    (hy.upper.trans (cap_le h.size i)) (by unfold val; positivity) hl hu (by positivity)
  exact ⟨he,hb.trans (advance h.size hy.lower hy.upper)⟩

def sequence (k x : ℕ) : ℕ → ℕ
  | 0 => 2^k
  | i+1 => improve k x (sequence k x i)

theorem sequence_correct (h : Input k x) (i : ℕ) : Accurate k x i (sequence k x i) := by
  induction i with
  | zero =>
    have he : residual (val k x) (val k (sequence k x 0)) = 1-val k x := by
      simp [sequence,residual,val]
    constructor
    · rw [he]; linarith [h.upper]
    · rw [he]
      refine le_trans ?_ (le_max_left _ _)
      rw [pow_zero,pow_one]
      linarith [h.lower]
  | succ i ih => exact improve_correct h ih

end Newton
end UnitaryQFT.Preprocessing.Fast
