import UnitaryQFT.Product.DigitWeightData
import Mathlib.Algebra.Order.Floor.Semifield

/-! Each finite digit sum is a downward approximation. In the case
of one it is exactly one unit below one at the retained precision. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset
open scoped Real Classical

theorem reciprocal_eq {j : ℕ} (hj : 0 < j) (i : ℕ) :
    reciprocalBit j i = digitBit (1/(j:ℝ)) i := by
  by_cases h : j = 1
  · simp [reciprocalBit,digitBit,h]
  have hx : 1/(j:ℝ) ≠ 1 := by
    intro he
    rw [div_eq_iff (by positivity),one_mul] at he
    exact h (by exact_mod_cast he.symm)
  have he (n : ℕ) : ⌊(2:ℝ)^n*(1/(j:ℝ))⌋₊ = 2^n/j := by
    rw [← mul_div_assoc,mul_one,Nat.floor_div_natCast]
    have hn : (2:ℝ)^n = ↑((2:ℕ)^n) := by norm_cast
    rw [hn,Nat.floor_natCast]
  rw [reciprocalBit,digitBit,if_neg h,if_neg hx,he,he]
  have hr := Nat.mod_add_div (2^i) j
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hj]
  rw [pow_succ]
  constructor <;> intro <;> nlinarith

theorem digit_sum {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    (∑ i ∈ range n, digitMass x i) = (⌊2^n*x⌋₊:ℝ) / 2^n := by
  induction n with
  | zero => simp [Nat.floor_eq_zero.mpr h1]
  | succ n ih =>
    rw [sum_range_succ,ih,digitMass,digitBit,if_neg h1.ne]
    let a := ⌊2^n*x⌋₊
    let b := ⌊2^(n+1)*x⌋₊
    have ha := Nat.floor_le (by positivity : 0 ≤ 2^n*x)
    have hb := Nat.lt_floor_add_one (2^n*x)
    have hlo : 2*a ≤ b := by
      rw [show b = ⌊2^(n+1)*x⌋₊ from rfl, Nat.le_floor_iff (by positivity)]
      unfold a
      push_cast
      rw [pow_succ]
      nlinarith
    have hhi : b < 2*a+2 := by
      have hh := Nat.floor_le (by positivity : 0 ≤ 2^(n+1)*x)
      rw [pow_succ] at hh
      have hn : (b:ℝ) < 2*a+2 := by
        change (b:ℝ) ≤ _ at hh
        change _ < (a:ℝ) + 1 at hb
        nlinarith
      exact_mod_cast hn
    change (a:ℝ)/2^n + (if decide (2*a < b) then 1/2^(n+1) else 0) = (b:ℝ)/2^(n+1)
    simp only [decide_eq_true_eq,pow_succ]
    split
    · rw [show b = 2*a+1 by omega]
      push_cast
      field_simp
    · rw [show b = 2*a by omega]
      push_cast
      field_simp
      ring

theorem digit_one (n : ℕ) : (∑ i ∈ range n, digitMass 1 i) = 1-1/2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [digitMass,digitBit,↓reduceIte,pow_succ]
    field_simp
    ring

def digitTotal (w : ℕ) (x : ℝ) := ∑ b : Word w, digitMass x b.val

theorem digit_bounds (w : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ digitTotal w x ∧ digitTotal w x ≤ x ∧ x - digitTotal w x ≤ 1/2^(2^w) := by
  have he : digitTotal w x = ∑ i ∈ range (2^w), digitMass x i := by
    rw [digitTotal,sum_word_range]
    refine sum_congr rfl fun i hi => ?_
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]
  refine ⟨sum_nonneg (fun _ _ => by unfold digitMass; split <;> positivity),?_⟩
  rw [he]
  rcases h1.eq_or_lt with rfl|h
  · rw [digit_one]
    constructor <;> linarith [show 0 ≤ (1:ℝ)/2^(2^w) by positivity]
  rw [digit_sum hx h,div_le_iff₀ (by positivity),sub_le_iff_le_add,← add_div,
    le_div_iff₀ (by positivity)]
  constructor
  · rw [mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [mul_comm,add_comm]
    exact (Nat.lt_floor_add_one _).le

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
