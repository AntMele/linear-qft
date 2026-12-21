import UnitaryQFT.Reciprocal.Weights

/-! We first bound the untruncated sum. Every list of k degrees contributes one coefficient product with its own power of two. -/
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

def amount (p n : ℕ) := p * (32*n)

noncomputable def factor (t : Digits.Data) (s p j : ℕ) : ℂ :=
  (1 / 2^(amount p (1+j))) * coeff t s j * (t.arg.val (2^p))^j

theorem loss_sum (h : Valid t s p) :
    t.rows.loss s p t.arg = ∑ j : Word p, factor t s p j.val := by
  rw [Series.Parts.word_sum,Recenter.Block.loss,Inverse.recentered,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  symm
  refine (sum_subset (range_mono (Nat.pow_le_pow_right (by decide) h.levels))
    (f:=factor t s p) ?_).symm.trans ?_
  · intro j _ hj
    simp [factor,coeff,show ¬ j < 2^s from mt mem_range.mpr hj]
  · refine sum_congr rfl fun j hj => ?_
    simp only [factor,amount,coeff,if_pos (mem_range.mp hj),Nat.cast_pow,
      Nat.cast_ofNat,pow_mul]

theorem power_sum (h : Valid t s p) (k : ℕ) :
    t.rows.loss s p t.arg ^ k =
      ∑ j : Choices k p, value t s j / 2^(amount p (used j)) := by
  rw [loss_sum h]
  have hh : (∑ j : Word p, factor t s p j.val)^k =
      ∏ _i : Fin k, ∑ j : Word p, factor t s p j.val := by simp
  rw [hh,Fintype.prod_sum (κ:=fun _ => Word p)
    (fun _ : Fin k => fun j => factor t s p j.val)]
  refine sum_congr rfl fun j _ => ?_
  simp only [factor,prod_mul_distrib,prod_div_distrib,prod_pow_eq_pow_sum,prod_const_one]
  have he : ∑ i, amount p (1+(j i).val) = amount p (used j) := by
    simp [amount,←mul_sum,sum_add_distrib,used,total]
  rw [he,value,total]
  ring

theorem factor_norm (h : Valid t s p) (j : ℕ) :
    ‖factor t s p j‖ ≤ 1 / 2^(p*3) := by
  simp only [factor,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_ofNat]
  have hv := pow_le_one₀ (n:=j) (norm_nonneg _) (h.short.trans (show (1:ℝ)/4 ≤ 1 by norm_num))
  apply (mul_le_of_le_one_right (by positivity) hv).trans
  apply (mul_le_of_le_one_right (by positivity) (coeff_norm h _)).trans
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left p (by omega)))

theorem loss_bound (h : Valid t s p) :
    ‖t.rows.loss s p t.arg‖ ≤ 1 / 2^(p*2) := by
  rw [loss_sum h]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => factor_norm h j.val)).trans
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show p*3 = p+p*2 by omega,pow_add]
  exact le_of_eq (by field_simp)

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
