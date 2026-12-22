import UnitaryQFT.Strips.Atoms

/-! The weighted sum over one factor is at most one. Charging twice leaves enough decay to select the indices and to discard terms above the cutoff. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

def tax (k b : ℕ) (u : Pick p) := rate^(2*price k b u)

theorem exchange (hj : 6*n ≤ j) :
    (1/(2:ℝ)^j)*rate^(2*j) ≤ 1/2^n := by
  rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    pow_mul]
  have hg : (2:ℝ)^n ≤ (9/8)^j := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hj)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (mul_le_mul_of_nonneg_left hg (by unfold rate;positivity : (0:ℝ) ≤ (rate^2)^j)).trans_eq
    (by rw [←mul_pow];norm_num [rate])

theorem long_norm (v : Digit p) (h b : ℕ) :
    ‖atom k h b (some v)‖ ≤ 1 / (2:ℝ)^price k b (some v) := by
  rw [atom,price,norm_div,norm_pow,Complex.norm_ofNat,pow_add _ (delay p k)]
  unfold Digits.contribution
  split
  · rw [norm_div,norm_pow,Complex.norm_I,one_pow,norm_pow,Complex.norm_ofNat];field_simp;norm_num
  · rw [norm_zero,zero_div];positivity

variable (q : Ready p k h b d)
include q

theorem short_tax :
    ‖atom (p:=p) k h b none‖*tax (p:=p) k b none ≤ 1/16 := by
  rw [atom,tax,price,norm_div,norm_pow,Complex.norm_ofNat,
    div_eq_mul_one_div,mul_assoc]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (base_small q)
  simpa only [pow_zero,div_one] using exchange (n:=0) (j:=b) (by omega)

theorem long_tax (v : Digit p) :
    ‖atom k h b (some v)‖*tax k b (some v) ≤ 1/(2:ℝ)^(p+3) := by
  have hh : 6*(p+3) ≤ price k b (some v) := by
    rw [price];have := (lengths q).2;have := q.large;omega
  exact (mul_le_mul_of_nonneg_right (long_norm v h b) (by unfold tax rate;positivity)).trans
    (exchange hh)

theorem weight_bound :
    ∑ v : Pick p, ‖atom k h b v‖*tax k b v ≤ 1 := by
  rw [Fintype.sum_option]
  refine (add_le_add (short_tax q) (sum_le_sum (fun v _ => long_tax q v))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Digit,Tags,Fintype.card_prod,Fintype.card_bool,card_word,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_add]
  field_simp
  norm_num

theorem words_bound (j : ℕ) :
    ∑ u : Sequence p j, ‖weight k h b u‖*rate^(2*debit k b u) ≤ 1 := by
  have hh := pow_le_one₀ (n:=j) (sum_nonneg (s:=univ) (fun v _ =>
    mul_nonneg (norm_nonneg (atom k h b v)) (by unfold tax rate;positivity))) (weight_bound q)
  have h₀ := Fintype.prod_sum (κ:=fun _ => Pick p)
    (fun _ : Fin j => fun v => ‖atom k h b v‖*tax k b v)
  simp only [prod_const,card_univ,Fintype.card_fin] at h₀
  rw [h₀] at hh
  simpa only [weight,norm_prod,debit,mul_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib,tax]
    using hh

end

end Strips

end UnitaryQFT.Preprocessing.Wired
