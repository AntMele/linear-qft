import UnitaryQFT.Reciprocal.Cut

/-! We allow one factor 2^(pk) for the degree choices and another for the ordered indices. The remaining error at each order is at most 2⁻ᴾ. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Reciprocal

open Digits Inverse Calibration Recenter
open scoped Classical
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

theorem per_choice (h : Valid t s p) (hp : 0 < p) (hK : 2^p ≤ p*K) (j : Choices k p) :
    ‖value t s j / 2^(amount p (used j)) - retained t s K j‖ ≤ 1 / 2^(2^p + 2*(p*k)) := by
  unfold retained
  split
  · rw [←sub_div,norm_div,norm_pow,Complex.norm_ofNat]
    have hn := exponents hp j
    calc
      _ ≤ (2^((p+2)*(used j)) * (1 / 2^(2^p))) / 2^(amount p (used j)) :=
        div_le_div_of_nonneg_right (digit_bound h j) (by positivity)
      _ ≤ (2^((p+2)*(used j)) * (1 / 2^(2^p))) / 2^((p+2)*(used j) + 2*(p*k)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hn)
      _ = _ := by rw [pow_add,pow_add];field_simp
  next hu =>
    rw [sub_zero,norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (value_norm h j) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (long_exponents hK j hu)))

noncomputable def poly (t : Digits.Data) (s p K k : ℕ) :=
  ∑ j : Choices k p, retained t s K j

theorem poly_bound (h : Valid t s p) (hp : 0 < p) (hK : 2^p ≤ p*K) (k : ℕ) :
    ‖t.rows.loss s p t.arg ^ k - poly t s p K k‖ ≤ 1 / 2^(2^p+p*k) := by
  rw [power_sum h,poly,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => per_choice h hp hK j)).trans
  rw [sum_const,card_univ,choices_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    two_mul,←add_assoc,pow_add _ (2^p+p*k)]
  exact le_of_eq (by field_simp)

noncomputable def batch (t : Digits.Data) (s p K m k : ℕ) :=
  ∑ _ : Inverse.Ordered m k, poly t s p K k

theorem batch_bound (h : Valid t s p) (hp : 0 < p) (hK : 2^p ≤ p*K)
    (hm : m ≤ 2^p) (k : ℕ) :
    ‖Inverse.term m (t.rows.loss s p t.arg) k - batch t s p K m k‖ ≤ 1 / 2^(2^p) := by
  rw [Inverse.term,batch,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun _ _ => poly_bound h hp hK k)).trans
  have hc : Fintype.card (Inverse.Ordered m k) ≤ 2^(p*k) :=
    (Inverse.ordered_le m k).trans (by rw [pow_mul];exact Nat.pow_le_pow_left hm _)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hl : (Fintype.card (Inverse.Ordered m k):ℝ) ≤ 2^(p*k) := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (1:ℝ) / 2^(2^p+p*k))).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
