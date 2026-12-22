import HexagonV2.Overlap.Bounds
import UnitaryQFT.Quantum.BitExpansion

/-!
# Expanding a product into input and output bit tests

For each product we list one pair of bit tests for every pair of
positions. The sum of the coefficient norms is at most the absolute
value of the scalar multiplying the two binary fractions.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {X I D : Type} [Fintype I] [Fintype D]

def mass (T : BitTests X D) := ∑ d, ‖T.coeff d‖

def combine (T : BitTests X I) (U : BitTests X D) : BitTests X (I ⊕ D) :=
  ⟨Sum.elim T.input U.input,Sum.elim T.output U.output,Sum.elim T.coeff U.coeff⟩

theorem combine_mass (T : BitTests X I) (U : BitTests X D) :
    mass (combine T U) = mass T + mass U := by
  simp [mass,combine,Fintype.sum_sum_type]

theorem combine_gen (T : BitTests X I) (U : BitTests X D) (y x : X) :
    (combine T U).asTests.generator y x = T.asTests.generator y x +
      U.asTests.generator y x := by
  simp [combine,Taylor.BitTests.asTests,Taylor.Tests.generator,Fintype.sum_sum_type]

variable {B : I → Type} [∀ i, Fintype (B i)]

def bundle (T : ∀ i, BitTests X (B i)) : BitTests X (Σ i, B i) :=
  ⟨fun d => (T d.1).input d.2,fun d => (T d.1).output d.2,fun d => (T d.1).coeff d.2⟩

theorem bundle_mass (T : ∀ i, BitTests X (B i)) :
    mass (bundle T) = ∑ i, mass (T i) := by
  simp [mass,bundle,Fintype.sum_sigma]

theorem bundle_gen (T : ∀ i, BitTests X (B i)) (y x : X) :
    (bundle T).asTests.generator y x = ∑ i, (T i).asTests.generator y x := by
  simp [bundle,Taylor.BitTests.asTests,Taylor.Tests.generator,Fintype.sum_sigma]

def pairTests (r s : ℕ) (f h : X → ℕ) (c : ℂ) : BitTests X (Fin r × Fin s) :=
  ⟨fun j x => (f x).testBit j.1.val,
   fun j y => (h y).testBit j.2.val,
   fun j => c * weight r j.1 * weight s j.2⟩

theorem pairTests_gen (r s : ℕ) (f h : X → ℕ) (c : ℂ) (y x : X) :
    (pairTests r s f h c).asTests.generator y x =
      c * frac r (f x) * frac s (h y) := by
  rw [← bit_sum,← bit_sum,Tests.generator,of_apply,Fintype.sum_prod_type,
    mul_sum _ _ c,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [BitTests.asTests,pairTests]
  ring

theorem pairTests_mass (r s : ℕ) (f h : X → ℕ) (c : ℂ) :
    mass (pairTests r s f h c) ≤ ‖c‖ := by
  have hw (r : ℕ) (i : Fin r) : ‖(weight r i:ℂ)‖ = weight r i := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by unfold weight; positivity)]
  simp only [mass,pairTests,Fintype.sum_prod_type,norm_mul,hw,← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_right (by unfold weight; positivity) (total_weight s)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (total_weight r))

def signTests (r : ℕ) (f : X → ℕ) (h : X → Bool) (c : ℂ) : BitTests X (Fin r) :=
  ⟨fun j x => (f x).testBit j.val,fun _ => h,fun j => c * weight r j⟩

theorem signTests_gen (r : ℕ) (f : X → ℕ) (h : X → Bool) (c : ℂ) (y x : X) :
    (signTests r f h c).asTests.generator y x =
      c * frac r (f x) * (if h y then 1 else 0) := by
  rw [← bit_sum,Tests.generator,of_apply,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [BitTests.asTests,signTests]
  ring

theorem signTests_mass (r : ℕ) (f : X → ℕ) (h : X → Bool) (c : ℂ) :
    mass (signTests r f h c) ≤ ‖c‖ := by
  have hw (i : Fin r) : ‖(weight r i:ℂ)‖ = weight r i := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by unfold weight; positivity)]
  simp only [mass,signTests,norm_mul,hw,← mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (total_weight r)

end HexagonV2.Correction
