import UnitaryQFT.Product.RemainderBudget
import UnitaryQFT.Synthesis.Polynomial

/-! The diagonal Taylor expansion of the small phase in Appendix G.6.
One random word selects a term for the entire correction. The error
bound holds uniformly in both inputs. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset Matrix LinearQFT Taylor UnitaryQFT.Correction

variable {s p q : ℕ}

def tests (s p q : ℕ) : ShiftTests s (Label s p q) where
  input _ := readX
  output _ := readY
  coeff j := ((2*Real.pi:ℝ):ℂ) * Complex.I * coeff j

def degree (s q : ℕ) := (4*s)/q

/-- The shared expansion uses 7/8. The diagonal case in Appendix K
uses (4/7)(7/8) = 1/2, so the cubic needs no preliminary scaling. -/
def series (p q : ℕ) (w : Shift s) :=
  (4/7:ℂ) * poly (tests s p q) (degree s q) (0,0) w.2 w.1

theorem generator (p q : ℕ) (w : Shift s) :
    ((tests s p q).atShift (0,0)).asTests.generator w.2 w.1 =
      ((2*Real.pi * approx p q w : ℝ):ℂ) * Complex.I := by
  simp only [tests,ShiftTests.atShift, BitTests.asTests, Tests.generator, of_apply,
    approx,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp
  ring

theorem budget (h : 8*(∑ i : Label s p q, |coeff i|) ≤ 1/(2:ℝ)^q) :
    ∑ i, ‖(tests s p q).coeff i‖ ≤ 1/(2:ℝ)^q := by
  have he (i : Label s p q) :
      ‖(tests s p q).coeff i‖ = 2*Real.pi*|coeff i| := by
    simp [tests,Complex.norm_real,Real.norm_eq_abs, Real.pi_pos.le]
  simp only [he,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8)
    (sum_nonneg fun _ _ => abs_nonneg _)).trans h

theorem truncation (hq : 4 ≤ q)
    (h : ∑ i, ‖(tests s p q).coeff i‖ ≤ 1/(2:ℝ)^q) (w : Shift s) :
    ‖series p q w - (1/2:ℂ)*turn (approx p q w)‖ ≤ 1/(2:ℝ)^(4*s) := by
  let z := ((tests s p q).atShift (0,0)).asTests.generator w.2 w.1
  let d := degree s q
  have he : ‖z‖ ≤ 1/(2:ℝ)^q := by
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum ?_) h)
    intro i _
    change ‖(tests s p q).coeff i * (if readY i w.2 then 1 else 0) *
      (if readX i w.1 then 1 else 0)‖ ≤ _
    split_ifs <;> simp
  have he' : ‖z‖ ≤ 1/2 := he.trans (one_div_le_one_div_of_le (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ q by omega)))
  have hs : ‖z‖ / (↑(d+1).succ:ℝ) ≤ 1/2 :=
    (div_le_self (norm_nonneg _) (by norm_cast; omega)).trans he'
  have ee : turn (approx p q w) = Complex.exp z := by rw [show z = _ from generator p q w];rfl
  rw [series,poly_eq,ee, ← mul_assoc, show (4/7:ℂ)*(7/8) = 1/2 by norm_num, ← mul_sub,norm_mul,norm_sub_rev]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℂ)‖ ≤ 1)).trans ?_
  refine (Complex.exp_bound' hs).trans ?_
  have hf : 1 ≤ (↑(d+1).factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hf) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) he _) (by norm_num)).trans ?_
  rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.lt_mul_div_succ (4*s) (by omega : 0 < q)

abbrev Terms (s p q : ℕ) := Sequence (Label s p q) (degree s q)
abbrev Draws (s p q : ℕ) := Word (32*s) → Option (Terms s p q)

theorem term_count (hq : 4 ≤ q) (hc : Fintype.card (Label s p q) ≤ 2^(6*q)) :
    Fintype.card (Terms s p q) ≤ 2^(28*s) := by
  let d := degree s q
  have hd : q*d ≤ 4*s := Nat.mul_div_le _ _
  have hd' : d ≤ q*d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Fintype.card_sigma]
  refine (sum_le_sum (g:=fun _ => 2^(6*q*d)) ?_).trans ?_
  · intro j _
    rw [Fintype.card_pi_const]
    apply (Nat.pow_le_pow_left hc j.val).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (show j.val ≤ d from Nat.le_of_lt_succ j.isLt))
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have h := Nat.mul_le_mul_right (2^(6*q*d)) (Nat.lt_two_pow_self (n:=d))
    rw [← pow_add] at h
    refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_assoc]
    omega

def sample (p q : ℕ) (r : Draws s p q) (w : Shift s) :=
  draw r fun j => unitPart (UnitaryQFT.Correction.weight (tests s p q) (degree s q) j) *
    accept (tests s p q) (0,0) w.2 w.1 j

def GoodDraw (r : Draws s p q) :=
  ∀ w : Shift s, ‖sample p q r w - series p q w‖ ≤ 1/(2:ℝ)^(4*s)

theorem draw_exists (hq : 4 ≤ q) (hc : Fintype.card (Label s p q) ≤ 2^(6*q))
    (h : ∑ i, ‖(tests s p q).coeff i‖ ≤ 1/(2:ℝ)^q) :
    ∃ r : Draws s p q, GoodDraw r := by
  have h8 : 8 ≤ (2:ℝ)^q := (by norm_num : (8:ℝ) ≤ 2^4).trans
    (pow_le_pow_right₀ (by norm_num) hq)
  let T := tests s p q
  let W := UnitaryQFT.Correction.weight T (degree s q)
  have ht : ∑ i, ‖W i‖ ≤ 1 :=
    (T.atShift (0,0)).total_weight _ (h.trans (one_div_le_one_div_of_le (by norm_num) h8))
  have hs : ∑ i, ‖(4/7:ℂ)*W i‖ ≤ 1 := by
    simp_rw [norm_mul, ← mul_sum]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num : ‖(4/7:ℂ)‖ ≤ 1)).trans ht
  have he (z : ℂ) : unitPart ((4/7:ℂ)*z) = unitPart z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [unitPart,if_neg (mul_ne_zero (by norm_num) hz),unitPart,if_neg hz,norm_mul]
    norm_num
    field_simp
  obtain ⟨r,hr⟩ := draw_bound hs (32*s)
  refine ⟨r,fun w => ?_⟩
  have h₁ := hr (accept T (0,0) w.2 w.1) (by intro j; unfold accept; split_ifs <;> simp)
  simp_rw [he, mul_assoc (4/7:ℂ), ← mul_sum] at h₁
  apply h₁.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 32*s = 28*s+4*s by omega,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast term_count hq hc) (by positivity)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
