import LinearQFT.Accuracy.Arbitrary

/-! The example ε = 2^(-n^(1/3)) in the first open question. -/

noncomputable section
namespace LinearQFT.AccuracyBounds
open Factory Filter

def root (n : ℕ) := (n:ℝ) ^ ((1:ℝ)/3)

def exampleError (n : ℕ) := (2:ℝ) ^ (-root n)

variable {n : ℕ}

theorem cube (n : ℕ) : root n ^ 3 = (n:ℝ) := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem cube_ceiling (hn : 0 < n) :
    n ≤ ⌈root n⌉₊^3 ∧ ⌈root n⌉₊^3 ≤ 8*n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ root n := Real.one_le_rpow hn' (by norm_num)
  have hc : root n ≤ (⌈root n⌉₊:ℝ) := Nat.le_ceil _
  have hu : (⌈root n⌉₊:ℝ) ≤ 2*root n := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ root n)]
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ root n) hc 3
  have hf := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3
  rw [cube] at he
  rw [mul_pow,cube] at hf
  norm_num at hf
  exact ⟨by exact_mod_cast he,by exact_mod_cast hf⟩

theorem example_length (n : ℕ) :
    (n:ℝ) / exampleError n ≤ (2:ℝ)^(bits n + ⌈root n⌉₊) := by
  rw [exampleError,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul,pow_add,← Real.rpow_natCast (2:ℝ) ⌈root n⌉₊]
  exact mul_le_mul (by exact_mod_cast (bits_fit n).le)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    (by positivity) (by positivity)

theorem example_linear (S : Setup) :
    ∀ᶠ n in atTop, ∃ a : ℕ, Attainable n (exampleError n) (65*gateConstant S*n) a ∧
      (a : ℝ) ≤ 16*(spaceConstant S:ℝ)*(n:ℝ)^((2:ℝ)/3) := by
  filter_upwards [eventually_gt_atTop 0,bits_pow_eventually 3] with n hn h3
  let l := bits n + ⌈root n⌉₊
  have ht := cube_ceiling hn
  have hb : bits n ≤ ⌈root n⌉₊ := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (h3.trans ht.1)
  have hl : l ≤ 2*⌈root n⌉₊ := by unfold l; omega
  have he : l^3 ≤ 64*n := by
    have hu := Nat.pow_le_pow_left hl 3
    rw [mul_pow] at hu
    omega
  have hp : 0 < root n := by unfold root; positivity
  have hε : 0 < exampleError n := by unfold exampleError; positivity
  have h1 : exampleError n ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ root n := Real.one_le_rpow hn' (by norm_num)
  have hx : (l:ℝ) ≤ 4*root n := by
    have hc : (l:ℝ) ≤ 2*⌈root n⌉₊ := by exact_mod_cast hl
    linarith [Nat.ceil_lt_add_one hp.le]
  have ha := by_length S hn hε h1 (show 0 < l by unfold l; have := bits_pos n; omega)
    (example_length n)
  refine ⟨spaceConstant S*l^2,ha.mono ?_ le_rfl,?_⟩
  · nlinarith [Nat.mul_le_mul_left (gateConstant S) he]
  · have hh : root n^2 = (n:ℝ)^((2:ℝ)/3) := by
      rw [root,← Real.rpow_mul_natCast (by positivity)]
      norm_num
    push_cast
    rw [← hh]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2) (Nat.cast_nonneg (α := ℝ) (spaceConstant S))]

end LinearQFT.AccuracyBounds
