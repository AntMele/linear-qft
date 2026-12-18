import LinearQFT.Blocks.Factorization

/-! Appendix A. A coupling retains precisely the next block. -/

noncomputable section
namespace LinearQFT.Blocks
open scoped Real

variable {a b q : ℕ}

def top (b : ℕ) (y : Word q) : Word (min b q) :=
  ↑(y.val / 2^(q-b) : ℕ)

theorem top_val (b : ℕ) (y : Word q) : (top b y).val = y.val / 2^(q-b) := by
  rw [top, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
    show min b q + (q-b) = q by omega]
  exact ZMod.val_lt y

def retained (b : ℕ) (j : Word a) (y : Word q) : ℂ := full j (top b y)

@[simp] theorem norm_retained (b : ℕ) (j : Word a) (y : Word q) :
    ‖retained b j y‖ = 1 := norm_full _ _

theorem retained_short (h : q ≤ b) (j : Word a) (y : Word q) :
    retained b j y = full j y := by
  simp [retained, full, top_val, Nat.sub_eq_zero_of_le h, min_eq_right h]

/-- With a full next block, the discarded bits are exactly the remainder. -/
theorem split_phase (h : b ≤ q) (j : Word a) (y : Word q) :
    full j y = retained b j y *
      turn ((j.val : ℝ) * (y.val % 2^(q-b) : ℕ) / 2^(a+q)) := by
  rw [retained, full, full, top_val, min_eq_left h, ← turn_add]
  congr 1
  have he := Nat.mod_add_div y.val (2^(q-b))
  have hr := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at hr
  have hp : (2:ℝ)^(a+q) = 2^(a+b)*2^(q-b) := by
    rw [← pow_add, show a+b+(q-b) = a+q by omega]
  rw [hp]
  field_simp
  linear_combination -(j.val : ℝ) * hr

def oneError (b : ℕ) : ℝ := 2 * π / 2^b
theorem oneError_pos (b : ℕ) : 0 < oneError b := by unfold oneError; positivity

theorem retained_error (b : ℕ) (j : Word a) (y : Word q) :
    ‖retained b j y - full j y‖ ≤ oneError b := by
  by_cases h : q ≤ b
  · rw [retained_short h, sub_self, norm_zero]
    exact (oneError_pos _).le
  have hh : b ≤ q := by omega
  let z := y.val % 2^(q-b)
  have hz : (z : ℝ) < 2^(q-b) := by
    exact_mod_cast Nat.mod_lt y.val (by positivity : 0 < 2^(q-b))
  have hj : (j.val : ℝ) < 2^a := by exact_mod_cast ZMod.val_lt j
  rw [norm_sub_rev, split_phase hh, ← mul_sub_one, norm_mul, norm_retained, one_mul]
  refine (turn_small _).trans ?_
  rw [abs_of_nonneg (by positivity), oneError, ← mul_div_assoc]
  have hnum := mul_le_mul hj.le hz.le (Nat.cast_nonneg _) (by positivity)
  have he : (2:ℝ)^(a+q) = (2^a * 2^(q-b)) * 2^b := by
    rw [← pow_add, ← pow_add, show a+(q-b)+b = a+q by omega]
  rw [he]
  change 2 * π * (j.val * (z:ℝ)) / _ ≤ _
  calc
    _ ≤ 2 * π * (2^a * 2^(q-b)) / (2^a * 2^(q-b) * 2^b) := by gcongr
    _ = _ := by field_simp

end LinearQFT.Blocks
