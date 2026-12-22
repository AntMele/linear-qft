import UnitaryQFT.Fast.Complexity
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-! Pair successive terms of arctan(1/b) to keep all numerators nonnegative. Every interval carries the power of b relative to its first term. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

noncomputable section

def pair (b i : ℕ) : ℝ := 1/(b*(4*(i:ℝ)+1)) - 1/((b:ℝ)^3*(4*i+3))
def series (b i n : ℕ) : ℝ := ∑ j ∈ range n, pair b (i+j) / (b:ℝ)^(4*j)

theorem split (b i n t : ℕ) :
    series b i (n+t) = series b i n + series b (i+n) t / (b:ℝ)^(4*n) := by
  rw [series,sum_range_add,series,series,sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_add,pow_add,div_div,add_assoc,mul_comm ((b:ℝ)^(4*j))]

theorem one (b i : ℕ) : series b i 1 = pair b i := by simp [series]

theorem pair_bounds (hb : 2 ≤ b) (i : ℕ) : 0 ≤ pair b i ∧ pair b i ≤ 1/2 := by
  have he : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hm : (b:ℝ) ≤ b^3 := le_self_pow₀ (by linarith) (by decide)
  unfold pair
  constructor
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hm (by linarith) (by positivity) (by positivity))
  · exact (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le (by norm_num)
      (he.trans (le_mul_of_one_le_right (by positivity) (by linarith))))

theorem bounded (hb : 2 ≤ b) (i n : ℕ) : 0 ≤ series b i n ∧ series b i n ≤ 1 := by
  induction n generalizing i with
  | zero => simp [series]
  | succ n ih =>
    rw [add_comm,split,one]
    have hi := ih (i+1)
    have he : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hu : (2:ℝ) ≤ b^(4*1) := he.trans (le_self_pow₀ (by linarith) (by decide))
    refine ⟨add_nonneg (pair_bounds hb i).1 (div_nonneg hi.1 (by positivity)),?_⟩
    exact (add_le_add (pair_bounds hb i).2
      ((div_le_div_of_nonneg_right hi.2 (by positivity)).trans
        (one_div_le_one_div_of_le (by norm_num) hu))).trans (by norm_num)

def term (b n : ℕ) : ℝ := (-1)^n * (b:ℝ)⁻¹^(2*n+1) / ↑(2*n+1)

theorem two_terms (hb : 2 ≤ b) (i : ℕ) :
    term b (2*i) + term b (2*i+1) = pair b i / (b:ℝ)^(4*i) := by
  have hh : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : (-1:ℝ)^(2*i) = 1 := by rw [pow_mul];norm_num
  rw [term,term,pow_succ (-1:ℝ), he, show 2*(2*i)+1 = 4*i+1 by omega,
    show 2*(2*i+1)+1 = 4*i+3 by omega,inv_pow,inv_pow,pow_add,pow_add,pair]
  push_cast
  field_simp
  ring

theorem even_sum (hb : 2 ≤ b) (n : ℕ) : (∑ j ∈ range (2*n), term b j) = series b 0 n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,split,one,zero_add,add_assoc,two_terms hb]

end

end UnitaryQFT.Preprocessing.PiTable
