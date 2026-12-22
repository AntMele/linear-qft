import UnitaryQFT.Sampling.Indices

/-! Average over the digit positions and the degrees. The factors 2^(pk) left after each average pay for the next set of choices. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

abbrev Bits (K p : ℕ) := Positions K p × Test (reserve p)

noncomputable def givenDegrees (t : Digits.Data) (s : ℕ) (j : Choices k p) (x : Bits K p) :=
  if h : used j ≤ K then sample t s j (front h x.1) x.2 else 0

theorem sum_digits (hp : 0 < p) (hk : 0 < k) (hK : K*p ≤ 2*2^p)
    (j : Choices k p) (hu : used j ≤ K) :
    avg (fun u : Positions (used j) p =>
      avg (fun v : Test (reserve p) => sample t s j u v)) =
    63*2^(p+p*k+p*k)*(kept t s j / 2^(amount p (used j))) := by
  have hn : k ≤ used j := Nat.le_add_right _ _
  simp only [sample_avg hp hk hn hK hu]
  rw [avg,positions_card,Nat.cast_pow,Nat.cast_ofNat,←sum_div,←mul_sum,kept,coins,
    pow_add _ (p+p*k+p*k)]
  field_simp

theorem degree_avg (hp : 0 < p) (hk : 0 < k) (hK : K*p ≤ 2*2^p) (j : Choices k p) :
    avg (givenDegrees t s j (K:=K)) = 63*2^(p+p*k+p*k)*retained t s K j := by
  by_cases hu : used j ≤ K
  · rw [avg_pairs]
    simp only [givenDegrees,dif_pos hu,retained,if_pos hu]
    refine (average_front hu (fun u : Positions (used j) p =>
        avg (fun v : Test (reserve p) => sample t s j u v))).trans ?_
    exact sum_digits hp hk hK j hu
  · unfold givenDegrees
    simp [retained,hu,avg_constant]

abbrev Rows (K p : ℕ) := Choices K p × Bits K p

noncomputable def givenIndices (t : Digits.Data) (s : ℕ) (hk : k ≤ K) (z : Rows K p) :=
  givenDegrees t s (front hk z.1) z.2

theorem row_avg (hp : 0 < p) (hk : 0 < k) (hK : K*p ≤ 2*2^p) (he : k ≤ K) :
    avg (givenIndices t s he (p:=p)) = 63*2^(p+p*k)*poly t s p K k := by
  rw [avg_pairs]
  simp only [givenIndices,degree_avg hp hk hK]
  rw [avg_mul,average_front he (retained t s K),avg,choices_card,Nat.cast_pow,Nat.cast_ofNat,
    pow_add _ (p+p*k),poly]
  field_simp

end Sampling

end UnitaryQFT.Preprocessing.Wired
