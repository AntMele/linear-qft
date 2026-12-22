import HexagonV2.Correction.Words

/-!
# Exact generator on the accepted inputs and outputs

We can define the tests arbitrarily on the other entries, since we
project away both excluded regions before taking the zero block.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

theorem word_generator (a b : Data q g) (i : Fin g)
    (hd : allowed (2^r) a.2) (hk : valid (2^r) b.2) :
    (wordTests q r i).asTests.generator b a =
      tau * (residualAt a ((Overlap.output (2^q) g).symm b) i : ℂ) := by
  have hh := signed_frac (r:=r) (signed (b.2 i)) (by simpa using hk i)
  have he : (frac r (magnitude r i b):ℂ) - (if negative i b then (1:ℂ) else 0) =
      (signed (b.2 i):ℂ)/2^r := by
    simpa [magnitude,negative,apply_ite Complex.ofReal] using congrArg Complex.ofReal hh
  have hc : frac r (shift i a) = (a.2 i).val / (2:ℝ)^r := low_frac (hd i)
  simp only [wordTests,combine_gen,pairTests_gen,signTests_gen,left_frac,right_frac,hc]
  rw [sub_eq_iff_eq_add.mp he,residualAt,high_out]
  unfold largeCoeff unitCoeff right
  push_cast
  field_simp
  ring

theorem generator (a b : Data q g)
    (hd : allowed (2^r) a.2) (hk : valid (2^r) b.2) :
    (tests q r g).asTests.generator b a = tau * (Overlap.residual a b:ℂ) := by
  rw [tests,bundle_gen,Overlap.residual,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i _ => word_generator a b i hd hk

def cutoff (M g W : ℕ) [NeZero M] : Sq (Source M g) :=
  diagonal (fun a => if allowed W a.2 then 1 else 0)

def base (q r g : ℕ) : Sq (Data q g) :=
  filterOut (2^q) g (2^r) * circuit (2^q) g * cutoff (2^q) g (2^r)

theorem base_norm (q r g : ℕ) : ‖base q r g‖ ≤ 1 := by
  have hh : ‖filterOut (2^q) g (2^r)‖ ≤ 1 := mask_norm (fun _ => by split <;> simp)
  have hi : ‖cutoff (2^q) g (2^r)‖ ≤ 1 := mask_norm (fun _ => by split <;> simp)
  apply (norm_mul_le _ _).trans
  exact mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ hh (norm_nonneg _)
    (iso_op_le circuit_iso))) (norm_nonneg _) hi

theorem exact_correction (q r g : ℕ) :
    correct (tests q r g).asTests.generator (base q r g) =
      filterOut (2^q) g (2^r) * target (2^q) g * cutoff (2^q) g (2^r) := by
  ext b a
  simp only [correct,base,filterOut,cutoff,of_apply,Matrix.mul_diagonal,diagonal_mul]
  by_cases hd : allowed (2^r) a.2
  · by_cases hk : valid (2^r) b.2
    · simp only [hd,hk,if_true,mul_one,one_mul,generator a b hd hk,← corrected_entry]
      rw [mul_comm]
      congr 1
      unfold turn phase tau
      push_cast; ring_nf
    · simp [hk]
  · simp [hd]

end HexagonV2.Correction
