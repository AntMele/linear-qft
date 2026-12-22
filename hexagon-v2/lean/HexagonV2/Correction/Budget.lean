import HexagonV2.Correction.Generator

/-!
# Degree and error of the correction polynomial

There are four sums of bit products per overlapping word. The total
coefficient mass of each sum is bounded by the coefficient of its
word-level product. Thus no factor for the number of bits is lost.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

variable {l d p : ℕ}

theorem tau_norm : ‖tau‖ ≤ 8 := by
  simp only [tau,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  linarith [Real.pi_le_four]

theorem word_budget (q r : ℕ) (i : Fin g) :
    mass (wordTests q r i) ≤ 32 * (2:ℝ)^r / 2^q := by
  have hb : ‖largeCoeff q r‖ ≤ 8 * (2:ℝ)^r / 2^q := by
    simp only [largeCoeff,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    gcongr; exact tau_norm
  have hu : ‖unitCoeff q‖ ≤ 8 * (2:ℝ)^r / 2^q := by
    simp only [unitCoeff,norm_div,norm_pow,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      (tau_norm.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))))
      (by positivity)
  simp only [wordTests,combine_mass]
  apply (add_le_add (pairTests_mass _ _ _ _ _) (add_le_add (pairTests_mass _ _ _ _ _)
    (add_le_add (pairTests_mass _ _ _ _ _) (signTests_mass _ _ _ _)))).trans
  rw [norm_neg]
  refine (add_le_add hu (add_le_add hb (add_le_add hb hb))).trans ?_
  exact le_of_eq (by ring)

theorem budget (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q) :
    mass (tests q r g) ≤ 1/(2:ℝ)^(90*l) := by
  rw [tests,bundle_mass]
  have hg' : (g:ℝ) ≤ 2^l := by exact_mod_cast hg
  calc
    _ ≤ ∑ _ : Fin g, 32 * (2:ℝ)^r / 2^q := sum_le_sum (fun i _ => word_budget q r i)
    _ = (g:ℝ) * (32 * 2^r / 2^q) := by simp
    _ ≤ 2^l * (32 * 2^r / (2:ℝ)^q) := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show (32:ℝ) = 2^5 by norm_num,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem small (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q) :
    mass (tests q r g) ≤ 1/8 := by
  apply (budget hl hg hq).trans
  rw [show (8:ℝ) = 2^3 by norm_num]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

def polynomial (q r g d : ℕ) :=
  ∑ k ∈ range (d+1), term (tests q r g).asTests.generator (base q r g) k

def projected (q r g : ℕ) :=
  filterOut (2^q) g (2^r) * target (2^q) g * cutoff (2^q) g (2^r)

theorem polynomial_error (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q)
    (hd : p+1 ≤ 90*l*(d+1)) :
    ‖polynomial q r g d - projected q r g‖ ≤ 1/(2:ℝ)^p := by
  rw [norm_sub_rev,projected,← exact_correction,polynomial]
  let T := (tests q r g).asTests
  have hs : mass (tests q r g) ≤ 1/2 := (small hl hg hq).trans (by norm_num)
  have hn : 0 ≤ mass (tests q r g) := sum_nonneg fun _ _ => norm_nonneg _
  apply (remainder (base_norm q r g) T.generator_norm hn hs d).trans
  calc
    _ ≤ 2 * (1/(2:ℝ)^(90*l))^(d+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (budget hl hg hq) _) (by norm_num)
    _ ≤ _ := by
      rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hd

end HexagonV2.Correction
