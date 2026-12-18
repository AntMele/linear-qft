import LinearQFT.Resource.Band
import LinearQFT.Resource.Carries

/-!
Sensitivity of the omitted phase. The geometric sum for a fixed input bit
is exactly a scaled low-bit prefix of the other word. Its strict bound also
holds when the phase band already contains every nontrivial gate.
-/

noncomputable section
namespace LinearQFT.Resource
open Finset
open scoped Real

variable {p : ℕ}

def coefficient (w i : ℕ) (y : Word p) : ℝ :=
  2 * π * (2^i * (y.val % 2^(p-w-i) : ℕ) / (2:ℝ)^p)

def bitBudget (w : ℕ) : ℝ := 2 * π / 2^w

theorem bitBudget_pos (w : ℕ) : 0 < bitBudget w := by unfold bitBudget; positivity

theorem coefficient_bound (w i : ℕ) (y : Word p) :
    0 ≤ coefficient w i y ∧ coefficient w i y < bitBudget w := by
  constructor
  · unfold coefficient
    positivity
  by_cases he : w+i ≤ p
  · have hr : ((y.val % 2^(p-w-i) : ℕ):ℝ) < 2^(p-w-i) :=
      by exact_mod_cast Nat.mod_lt _ (by positivity : 0 < 2^(p-w-i))
    have hpow : (2:ℝ)^p = 2^i * 2^(p-w-i) * 2^w := by
      rw [← pow_add, ← pow_add, show i+(p-w-i)+w=p by omega]
    unfold coefficient bitBudget
    rw [hpow]
    calc
      _ < 2 * π * (2^i * 2^(p-w-i) / (2^i * 2^(p-w-i) * 2^w)) := by gcongr
      _ = _ := by field_simp
  · simpa [coefficient, show p-w-i=0 by omega, Nat.mod_one] using bitBudget_pos w

theorem delta_sum (w : ℕ) (x y : Word p) :
    delta w x y = ∑ i ∈ range p, (digit x.val i:ℝ) * coefficient w i y := by
  rw [delta, omitted_prefix, Nat.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold coefficient
  push_cast
  ring

theorem delta_swap (w : ℕ) (x y : Word p) : delta w x y = delta w y x := by
  rw [delta, omitted_swap, delta]

theorem delta_change (w : ℕ) (x x' y : Word p) :
    |delta w x' y - delta w x y| ≤ bitBudget w * differences p x.val x'.val := by
  rw [delta_sum, delta_sum, ← sum_sub_distrib, differences, Nat.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [digit_if, digit_if]
  have hi := coefficient_bound w i y
  cases x.val.testBit i <;> cases x'.val.testBit i <;>
    simp [abs_of_nonneg hi.1, hi.2.le]

theorem residual_swap (w : ℕ) (x y : Word p) : residual p w (x,y) = residual p w (y,x) := by
  simp only [residual]
  rw [delta_swap]

theorem shift_single (w s : ℕ) (x y : Word p) :
    ‖residual p w (x+2^s,y) - residual p w (x,y)‖ ≤ bitBudget w * changed s x := by
  refine (phase_lipschitz _ _).trans ?_
  simp only [neg_sub_neg, abs_sub_comm (delta w x y)]
  simpa only [changed_mod] using delta_change w x (x+2^s) y

/-- The single-label transition bound. -/
def alpha (w : ℕ) : ℝ := 12 * π^2 / 4^w

theorem alpha_pos (w : ℕ) : 0 < alpha w := by unfold alpha; positivity

theorem budget_sq (w : ℕ) : bitBudget w^2 * 6 = 2 * alpha w := by
  unfold bitBudget alpha
  rw [div_pow, ← pow_mul, Nat.mul_comm w 2, pow_mul, show (2:ℝ)^2=4 by norm_num]
  ring

theorem mean_shift (p w s : ℕ) :
    (∑ x : Word p, ∑ y : Word p, ‖residual p w (x+2^s,y) - residual p w (x,y)‖^2)
      ≤ (2:ℝ)^p * (2^p * (2 * alpha w)) := by
  calc
    _ ≤ ∑ x : Word p, ∑ _ : Word p, (bitBudget w * changed s x : ℝ)^2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        pow_le_pow_left₀ (norm_nonneg _) (shift_single w s x y) _
    _ = (2:ℝ)^p * (bitBudget w ^ 2 * ∑ x : Word p, (changed s x:ℝ)^2) := by
      simp only [sum_const, card_univ, card_word, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_pow, ← Finset.mul_sum]
    _ ≤ (2:ℝ)^p * (bitBudget w ^ 2 * (6 * 2^p)) := by
      have := (moments p s).2
      gcongr
    _ = _ := by rw [← budget_sq]; ring

end LinearQFT.Resource
