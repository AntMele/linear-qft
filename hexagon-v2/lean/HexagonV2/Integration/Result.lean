import HexagonV2.Integration.Degrees
import HexagonV2.Atoms.Family
import HexagonV2.Mean.Reduction

/-!
# The mean represents the nonconstant correction

On accepted inputs and outputs the grouped expansion approximates
the residual phase minus one. Its error is multiplied by seven. The
conditional error is incurred only once, on averaging the samples.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)
open scoped Classical

variable {p q t g m D u a c n h k r e : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

theorem combined_error (p : ℕ) :
    1/(2:ℝ)^(8*2^p) + 7*(1/2^(6*2^p)) ≤ 1/2^(3*2^p) := by
  have h : 1/(2:ℝ)^(8*2^p) ≤ 1/2^(6*2^p) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ 1/(2:ℝ)^(6*2^p) + 7*(1/2^(6*2^p)) := add_le_add_right h _
    _ = 2^3/2^(6*2^p) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by have := Nat.two_pow_pos p; omega)

variable {T : HexagonV2.Degrees.Sampler m p a}
  {R : Replicator m n p k c}
  {K : Checker n p (2^h) r}
  {L : BatchReader n h k (D+2) u e}
  {P Q : Correction.Data q g × Bits T R K L → ℂ}

theorem integrate (hp : 16 ≤ p) (hqt : t+128*p ≤ q) (hq : q*(g+1) = 2^p)
    (hm : m*2^D = 2^p) (hr : ∀ x J : Counts m p, active x J →
      Requested (need h (x,J)) (path R h (x,J)) ∧ Sized (2^h) x J (need h (x,J)))
    (hw : Pointwise T R K L t P Q) :
    Mean.represents q t g P Q (1/2^(3*2^p)) := by
  intro α β hα hβ
  obtain ⟨z,hs,hz,he⟩ := Atoms.family hp hqt hq hm α β hα hβ
  have hn : m ≤ 2^p := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^D)).trans_eq hm
  have h₁ := averaged hw α β
  rw [sampler_average T R hr α β z hz] at h₁
  have h₂ := Expansion.approximates hp hn hs
  rw [he] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ?_).trans (combined_error p))
  rw [← mul_sub, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left h₂ (by norm_num)

/-- The parameter choices already supply the routing and length hypotheses. -/
theorem Setup.integrate {s B : ℕ} (Z : Setup p q t g s c r e B)
    {T : HexagonV2.Degrees.Sampler (2^Z.w) p a}
    {R : Replicator (2^Z.w) n p Z.k c}
    {K : Checker n p (2^Z.h) r}
    {L : BatchReader n Z.h Z.k (Z.D+2) Z.u e}
    {P Q : Correction.Data q g × Bits T R K L → ℂ}
    (hw : Pointwise T R K L t P Q) :
    Mean.represents q t g P Q (1/2^(3*2^p)) := by
  refine Ports.integrate Z.large Z.span Z.scale Z.groups ?_ hw
  intro x J ha
  refine ⟨?_,Z.sized x J⟩
  intro V _
  exact Z.requested R ha

end HexagonV2.Ports
